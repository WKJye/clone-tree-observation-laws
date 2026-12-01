"""Exact positive atoms of the first-hit J¹ law at N=3, for finitely many types."""

import argparse
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import sys

from finite_types import Model, enumerate_law, hit_probability, untyped
from finite_law import score_bounds


def apply(matrix, vector):
    return tuple(sum((a*b for a, b in zip(row, vector)), F(0)) for row in matrix)


def solve_resolvent(matrix, rhs):
    """Return (I-M)^(-1) rhs for the transient rational matrix M."""
    rows = [[int(i == j)-x for j, x in enumerate(row)] + [rhs[i]]
            for i, row in enumerate(matrix)]
    for i in range(len(rows)):
        pivot = rows[i][i]
        # I-M is a nonsingular M-matrix, with positive elimination pivots.
        assert pivot > 0
        for j in range(i+1, len(rows)):
            if rows[j][i]:
                ratio = rows[j][i]/pivot
                for col in range(i, len(rows)+1):
                    rows[j][col] -= ratio*rows[i][col]
    answer = [F(0)]*len(rows)
    for i in reversed(range(len(rows))):
        answer[i] = (rows[i][-1] - sum(rows[i][j]*answer[j]
                     for j in range(i+1, len(rows)))) / rows[i][i]
    return tuple(answer)


@dataclass(frozen=True)
class Excursions:
    stay: tuple       # diagonal of A0
    descend: tuple    # matrix A1
    branch: tuple     # column f
    finish: tuple     # column g

    @classmethod
    def from_model(cls, model):
        kinds = range(len(model.birth))
        totals = tuple(b+d for b, d in zip(model.birth, model.death))
        stay, descend, branch, finish = [], [], [], []
        for i in kinds:
            normal = model.birth[i]*(1-model.mutation[i])/totals[i]
            unchanged = normal*model.death[i]/totals[i]
            complete = normal*model.birth[i]/totals[i]
            bifurcate = F(0)
            row = []
            for j in kinds:
                mark = model.birth[i]*model.mutation[i]*model.transition[i][j]/totals[i]
                total_two = totals[i]+totals[j]
                unchanged += mark*model.death[j]/total_two
                row.append(mark*model.death[i]/total_two)
                complete += mark*(model.birth[i]+model.birth[j])/total_two
                bifurcate += mark*model.birth[i]*model.mutation[i]/total_two
            assert unchanged + sum(row) + complete == model.birth[i]/totals[i]
            stay.append(unchanged)
            descend.append(tuple(row))
            branch.append(bifurcate)
            finish.append(complete)
        return cls(tuple(stay), tuple(descend), tuple(branch), tuple(finish))

    def renew(self):
        return tuple(tuple(a + (self.stay[i] if i == j else 0)
                     for j, a in enumerate(row)) for i, row in enumerate(self.descend))

    def reduced(self):
        t = tuple(tuple(x/(1-self.stay[i]) for x in row) for i, row in enumerate(self.descend))
        w = tuple(f/(1-a) for f, a in zip(self.branch, self.stay))
        return t, w


@dataclass(frozen=True)
class ThreeCellLaw:
    success: F
    zero: F
    positive: tuple  # depth d=0..terms-1, atom J=2/(2+3d)
    remaining_positive: F


def law(model, founder=0, terms=6):
    if terms < 0 or not 0 <= founder < len(model.birth):
        raise ValueError("invalid founder or number of terms")
    system = Excursions.from_model(model)
    returns = system.renew()
    h = solve_resolvent(returns, system.finish)[founder]
    if not h:
        raise ValueError("N=3 cannot be reached from the given founder")
    positive_mass = solve_resolvent(returns, system.branch)[founder]/h
    trans, weight = system.reduced()
    atoms = []
    for _ in range(terms):
        atoms.append(weight[founder]/h)
        weight = apply(trans, weight)
    return ThreeCellLaw(h, 1-positive_mass, tuple(atoms), positive_mass-sum(atoms))


def same_law(model1, model2, founder1=0, founder2=0):
    terms = len(model1.birth) + len(model2.birth)
    return law(model1, founder1, terms).positive == law(model2, founder2, terms).positive


def finite_reference(model, founder, steps):
    """Terminal joint probabilities by depth, using the general whole-tree code."""
    full = enumerate_law(3, steps, model, founder)
    positive = defaultdict(F)
    for tree, mass in full.hit.items():
        lo, hi = score_bounds(untyped(tree))
        assert lo == hi  # All nonzero local scores arise from two equal leaves.
        if lo:
            depth = (2/lo-2)/3
            assert depth.denominator == 1
            positive[int(depth)] += mass
    return dict(positive), sum(full.hit.values())


def finite_excursions(system, founder, steps):
    frontier = {(founder, 0): F(1)}
    positive, success = defaultdict(F), F(0)
    for _ in range(steps//2):
        following = defaultdict(F)
        for (i, depth), mass in frontier.items():
            success += mass*system.finish[i]
            if system.branch[i]:
                positive[depth] += mass*system.branch[i]
            if system.stay[i]:
                following[i, depth] += mass*system.stay[i]
            for j, rate in enumerate(system.descend[i]):
                if rate:
                    following[j, depth+1] += mass*rate
        frontier = following
    return dict(positive), success


def selected_example():
    return Model((21,12), (7,4), (F(143,504),F(143,420)), ((0,1),(1,0)))


def verify():
    neutral = Model((2,), (1,), F(1,3), ((1,),))
    models = [neutral, selected_example(),
              Model((2,1), (1,3), (F(1,4), F(2,3)),
                    ((F(2,3),F(1,3)), (F(1,2),F(1,2)))),
              Model((1,2), (1,2), (F(0),F(1)), ((0,1),(1,0)))]
    count = 0
    for model in models:
        system = Excursions.from_model(model)
        for founder in range(len(model.birth)):
            assert law(model, founder).success == hit_probability(3, model, founder)
            for steps in (2,5,8):
                assert finite_reference(model, founder, steps) == finite_excursions(system, founder, steps)
                count += 1
    neutral_law = law(neutral)
    assert neutral_law.zero == 1 - F(1,18)
    v = F(2,9)
    mean_d = v*F(1,3)/(2*(1-v))
    ratio = mean_d/(1+mean_d)
    for depth, atom in enumerate(neutral_law.positive):
        assert atom == F(1,18)*(1-ratio)*ratio**depth
    mixed = selected_example()
    w0 = F(1859, 37800)
    rho = F(1,30)
    result = law(mixed, 0, 8)
    assert result.zero == 1-w0/(1-rho)
    assert result.positive == tuple(w0*rho**d for d in range(8))
    assert same_law(neutral, Model((1,), (2,), F(1,3), ((1,),)))
    assert not same_law(neutral, mixed)
    print(f"Verified {count} finite whole-tree comparisons, neutral laws and "
          "the heterogeneous geometric-atom example.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--terms", type=int, default=5)
    args = parser.parse_args()
    if args.verify:
        verify()
        return
    result = law(selected_example(), terms=args.terms)
    print(f"P(hit)={result.success}   P(J=0 | hit)={result.zero}")
    for d, atom in enumerate(result.positive):
        print(f"P(J={F(2,2+3*d)} | hit)={atom}")
    print(f"remaining positive mass={result.remaining_positive}")


if __name__ == "__main__":
    main()
