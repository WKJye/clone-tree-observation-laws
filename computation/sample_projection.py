"""Exact hierarchy for an arbitrary ordered, without-replacement sample at first hit.

The evolution propagates type totals and marked projections up to the sample
order. Only the optional verification enumerates complete clone trees.
"""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import permutations
from math import comb, perm
from pathlib import Path
import sys
from typing import NamedTuple

from finite_types import Model, Node, check_start, enumerate_law, hit_probability, vector
from finite_law import interval_text, score_bounds

ZERO, ONE = Fraction(0), Fraction(1)


class Marked(NamedTuple):
    kind: int
    slots: tuple
    children: tuple = ()


@lru_cache(maxsize=8192)
def slot_types(tree):
    """Map each slot (not each distinct marked clone) to its cell's type."""
    by_slot = {}

    def visit(node):
        for i in node.slots:
            by_slot[i] = node.kind
        for child in node.children:
            visit(child)
    if tree is not None:
        visit(tree)
    return tuple(by_slot[i] for i in range(len(by_slot)))


@lru_cache(maxsize=8192)
def insert_birth(tree, parent_slot, replace_parent, newborn_slot, mutant_kind,
                 keep_ancestor_types):
    """Project the birth, inserting the newborn in a specified output slot."""
    def rec(node):
        contains_parent = parent_slot in node.slots
        marks = [i + (i >= newborn_slot) for i in node.slots
                 if not (replace_parent and i == parent_slot)]
        children = [rec(child) for child in node.children]
        if contains_parent:
            if mutant_kind is None:
                marks.append(newborn_slot)
            else:
                children.append(Marked(mutant_kind, (newborn_slot,)))
        kind = node.kind if marks or keep_ancestor_types else -1
        return Marked(kind, tuple(sorted(marks)), tuple(sorted(children)))
    return rec(tree)


def changed(counts, kind, delta):
    return counts[:kind] + (counts[kind]+delta,) + counts[kind+1:]


@dataclass
class ProjectionLaw:
    # Each key is (population type totals, ordered marked projection).
    hit: dict
    success: Fraction
    hit_by_cutoff: Fraction

    @property
    def missed(self):
        return self.success - self.hit_by_cutoff

    def bound(self, test):
        """Conditionally enclose E f, given rational bounds test(z, tree) in [0,1]."""
        if self.success == 0:
            raise ValueError("conditioning event has zero probability")
        low, high = ZERO, self.missed
        for (counts, tree), mass in self.hit.items():
            a, b = test(counts, tree)
            if not 0 <= a <= b <= 1:
                raise ValueError("test must return bounds in [0,1]")
            low += mass*a
            high += mass*b
        return low/self.success, high/self.success


def projected_law(cells, sample, steps, model, founder=0, *, keep_ancestor_types=True):
    """Return a rational hit sublaw, integrating over all ordered marked tuples."""
    check_start(cells, model, founder)
    if not 0 <= sample <= cells or steps < 0:
        raise ValueError("require 0 <= sample <= target and steps >= 0")
    kinds = range(len(model.birth))
    start = tuple(int(i == founder) for i in kinds)
    founder_tree = Marked(founder, (0,))
    if cells == 1:
        return ProjectionLaw({(start, founder_tree if sample else None): ONE}, ONE, ONE)

    # Each rate is per parent cell. A same-type mutation remains marked.
    births = []
    for i in kinds:
        channels = [(i, None, model.birth[i]*(1-model.mutation[i]))]
        channels += [(j, j, model.birth[i]*model.mutation[i]*model.transition[i][j])
                     for j in kinds]
        births.append([(j, mark, rate) for j, mark, rate in channels if rate])

    @lru_cache(maxsize=None)
    def population_moves(counts):
        rate = sum(counts[i]*(model.birth[i]+model.death[i]) for i in kinds)
        totals = [ZERO for i in kinds]
        for i, count in enumerate(counts):
            for j, _, intensity in births[i]:
                totals[j] += count*intensity
        plus = tuple(changed(counts, j, 1) for j in kinds)
        return rate, tuple(totals), plus

    active = {(start, None): ONE}
    if sample:
        active[start, founder_tree] = ONE
    terminal = defaultdict(Fraction)
    hit_zero = ZERO
    for _ in range(steps):
        next_states = defaultdict(Fraction)
        for (counts, tree), mass in active.items():
            slots = slot_types(tree)
            order = len(slots)
            total, totals, plus = population_moves(counts)
            unit = mass/total
            at_boundary = sum(counts) + 1 == cells

            def emit_birth(target_order, j, new_tree, intensity):
                nonlocal hit_zero
                value = unit*intensity
                if at_boundary:
                    if target_order == 0:
                        hit_zero += value
                    if target_order == sample:
                        terminal[plus[j], new_tree] += value
                else:
                    next_states[plus[j], new_tree] += value

            # Old tuples survive all births, and deaths outside the tuple.
            for j, intensity in enumerate(totals):
                if intensity:
                    emit_birth(order, j, tree, intensity)
            if sum(counts) > 1:
                selected = Counter(slots)
                for i, count in enumerate(counts):
                    outside = count - selected[i]
                    if outside:
                        next_states[changed(counts, i, -1), tree] += unit*outside*model.death[i]

            # Tuples containing the newborn. In the first case the parent
            # is a retained slot. In the second the last input slot is used
            # solely to locate the parent, then replaced by the newborn.
            for parent_slot, i in enumerate(slots):
                actions = []
                if order < sample:
                    actions.append((False, order+1))
                if parent_slot == order-1:
                    actions.append((True, order))
                for replace, target_order in actions:
                    for j, tag, intensity in births[i]:
                        for new_slot in range(target_order):
                            projected = insert_birth(tree, parent_slot, replace, new_slot, tag,
                                                     keep_ancestor_types)
                            emit_birth(target_order, j, projected, intensity)
        active = next_states
        if not active:
            break
    normalizer = perm(cells, sample)
    hit = {key: value/normalizer for key, value in terminal.items()}
    assert sum(hit.values(), ZERO) == hit_zero
    success = hit_probability(cells, model, founder)
    assert 0 <= hit_zero <= success
    return ProjectionLaw(hit, success, hit_zero)


@lru_cache(maxsize=8192)
def score(tree):
    from finite_types import untyped
    def weighted(node):
        return Node(node.kind, len(node.slots), tuple(weighted(c) for c in node.children))
    return score_bounds(untyped(weighted(tree))) if tree is not None else (ZERO, ZERO)


def read_detection(carriers, sampled_cells, depth, minimum, error=ZERO):
    """Rational tail for a diploid heterozygous marker in sampled material."""
    error = Fraction(error)
    if (sampled_cells < 1 or not 0 <= carriers <= sampled_cells
            or depth < 0 or minimum < 0 or not 0 <= error <= 1):
        raise ValueError("invalid cell, read or error parameter")
    allele = Fraction(carriers, 2*sampled_cells)
    p = allele*(1-error) + (1-allele)*error
    return sum((comb(depth, x)*p**x*(1-p)**(depth-x)
                for x in range(minimum, depth+1)), ZERO)


def enumerate_sample(full_tree, sample):
    """Independent small-case reference: draw explicit cells from a whole tree."""
    cells = []
    def visit(node, address):
        cells.extend([address]*node.count)
        for i, child in enumerate(node.children):
            visit(child, (*address, i))
    visit(full_tree, ())
    out = Counter()
    for draw in permutations(range(len(cells)), sample):
        marks = defaultdict(list)
        for slot, cell in enumerate(draw):
            marks[cells[cell]].append(slot)
        def rec(node, address):
            children = [rec(child, (*address, i)) for i, child in enumerate(node.children)]
            kept = tuple(sorted(c for c in children if c is not None))
            here = tuple(marks[address])
            return Marked(node.kind, here, kept) if here or kept else None
        out[rec(full_tree, ())] += 1
    return out


def hide_unmarked_types(node):
    if node is None:
        return None
    children = tuple(sorted(hide_unmarked_types(c) for c in node.children))
    return Marked(node.kind if node.slots else -1, node.slots, children)


def verify():
    assert read_detection(0, 3, 10, 1) == 0
    assert read_detection(3, 3, 2, 1) == Fraction(3, 4)
    assert read_detection(1, 5, 1, 1, Fraction(1, 10)) == Fraction(9, 50)
    models = [
        Model((1,), (Fraction(1,3),), Fraction(1,2), ((1,),)),
        Model((2,1), (1,2), (Fraction(1,3),Fraction(1,2)),
              ((Fraction(1,2),Fraction(1,2)), (1,0))),
    ]
    cases = 0
    for model in models:
        for target, steps, samples in [(1,0,(0,1)), (3,4,(1,2,3)), (4,5,(0,3,4))]:
            full = enumerate_law(target, steps, model)
            for sample in samples:
                check = defaultdict(Fraction)
                for tree, prob in full.hit.items():
                    totals = [0] * len(model.birth)
                    def visit(node):
                        totals[node.kind] += node.count
                        for child in node.children:
                            visit(child)
                    visit(tree)
                    for projection, number in enumerate_sample(tree, sample).items():
                        check[tuple(totals), projection] += prob*number/perm(target, sample)
                result = projected_law(target, sample, steps, model)
                assert result.hit == check and result.success == full.hit_probability
                assert result.missed == full.omitted_success
                reduced = projected_law(target, sample, steps, model, keep_ancestor_types=False)
                expected = defaultdict(Fraction)
                for (z, a), mass in check.items():
                    expected[z, hide_unmarked_types(a)] += mass
                assert reduced.hit == expected and reduced.missed == result.missed
                cases += 1
    print(f"{cases} exact full-tree comparisons passed for both projections, "
          "including m=0, m=3 and m=N.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=4)
    parser.add_argument("--sample", type=int, default=3)
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--birth", default="2,1")
    parser.add_argument("--death", default="1,2")
    parser.add_argument("--mutation", default="1/3,1/2")
    parser.add_argument("--transition", default="1/2,1/2;1,0")
    parser.add_argument("--founder", type=int, default=0)
    parser.add_argument("--cdf", type=Fraction, default=ZERO)
    parser.add_argument("--sampled-types-only", action="store_true",
                        help="keep all ancestral nodes but hide types at unmarked nodes")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify()
        return
    try:
        if not 0 <= args.cdf <= 1:
            raise ValueError("--cdf must belong to [0,1]")
        u = vector(args.mutation) if "," in args.mutation else Fraction(args.mutation)
        model = Model(vector(args.birth), vector(args.death), u,
                      tuple(vector(row) for row in args.transition.split(";")))
        law = projected_law(args.cells, args.sample, args.steps, model, args.founder,
                            keep_ancestor_types=not args.sampled_types_only)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(f"target={args.cells} sample={args.sample} steps={args.steps} "
          f"terminal_projection_states={len(law.hit)}")
    print(f"success={law.success} hit_by_cutoff={law.hit_by_cutoff} omitted_success={law.missed}")
    if law.success:
        mean = law.bound(lambda z, tree: score(tree))
        second = law.bound(lambda z, tree: tuple(x*x for x in score(tree)))
        variance = max(ZERO, second[0]-mean[1]**2), min(Fraction(1,4), second[1]-mean[0]**2)
        print(f"conditional_mean={interval_text(*mean)}")
        print(f"conditional_second_moment={interval_text(*second)}")
        print(f"conditional_variance={interval_text(*variance)}")
        def lower_tail(z, tree):
            lo, hi = score(tree)
            return int(hi <= args.cdf), int(lo <= args.cdf)
        cdf = (ONE, ONE) if args.cdf == 1 else law.bound(lower_tail)
        print(f"conditional_cdf({args.cdf})={interval_text(*cdf)}")
    else:
        print("Conditional distribution undefined because the target cannot be reached.")


if __name__ == "__main__":
    main()
