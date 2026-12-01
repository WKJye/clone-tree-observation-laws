"""Independent sample enumeration on individual cells and terminal clone trees."""

from bisect import bisect_left
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb

from observed_pairs import Law, Model, compiled_solver, power_bounds, read_detection, solve
from finite_types import enumerate_law
from finite_law import Node, score_bounds


def cells_by_path(tree, path=()):
    yield from [(path, tree.kind)]*tree.count
    for i, child in enumerate(tree.children):
        yield from cells_by_path(child, path+(i,))


def prune(tree, weights, path=()):
    children = [prune(x,weights,path+(i,)) for i,x in enumerate(tree.children)]
    nonempty = tuple(child for child in children if child is not None)
    return Node(weights[path],nonempty) if nonempty or weights[path] else None


def exact_sample(tree, detection, grid):
    cells = list(cells_by_path(tree))
    outcome=[Q(0)]*len(grid)
    for (v,i),(w,j) in combinations(cells,2):
        tree_sample = prune(tree,Counter((v,w)))
        lo,hi = score_bounds(tree_sample)
        assert lo == hi
        seen=detection[i]*detection[j]
        outcome[bisect_left(grid,lo)] += seen
        outcome[0] += 1-seen
    return [x/comb(len(cells),2) for x in outcome]


def main():
    models=[Model([1,2],[Q(1,2),Q(1,3)],Q(2,3),[[Q(1,2),Q(1,2)],[1,0]]),
            Model([2,1,3],[1,Q(1,3),Q(2,5)],[Q(1,3),1,0],
                  [[0,1,0],[0,Q(1,2),Q(1,2)],[1,0,0]])]
    cases=0
    with compiled_solver() as exe:
        for model in models:
            detect=tuple(Q(2,2+i) for i in range(len(model.birth)))
            for n,steps in ((2,2),(3,6),(4,7)):
                full=enumerate_law(n,steps,model)
                for grid in [(Q(0),Q(1)),(Q(0),Q(1,3),Q(1,2),Q(2,3),Q(1))]:
                    exact=[Q(0)]*len(grid)
                    for tree,mass in full.hit.items():
                        for i,x in enumerate(exact_sample(tree,detect,grid)):
                            exact[i] += x*mass
                    observed=solve(exe,model,n,steps,detect,grid)
                    assert observed.hit[0] <= full.hit_probability <= observed.hit[1]
                    for a,b in zip(exact,observed.lower):
                        # The lower subprobability includes rounding and exactly
                        # the terminal histories retained by the finite cutoff.
                        gap=a-b*observed.hit[1]
                        assert 0 <= gap < Q(1,10**10), (a,b,gap)
                    cases+=1

    neutral=Law((0,1),(Q(1,2),Q(1,2)),(1,1),0,0,0)
    alt=Law((0,1),(Q(1,4),Q(3,4)),(1,1),0,0,0)
    assert power_bounds(neutral,alt,Q(1,2)) == (Q(3,4),Q(3,4))
    assert power_bounds(neutral,alt,Q(1,4),2) == (Q(9,16),Q(9,16))
    example=Law((0,Q(1,2),Q(2,3),1),(Q(1,4),Q(1,4),Q(1,4),Q(1,4)),(1,1),0,0,0)
    assert example.quantile(Q(3,4))==(Q(2,3),Q(2,3))
    assert example.quantile(Q(9,10))==(1,1)
    assert read_detection(4,Q(1,3),2)==Q(11,27)
    assert read_detection(0,Q(1,3),1)==0
    print(f"{cases} two/three-type cutoff laws matched individual-cell sampling; "
          "two exact NP powers, two score-support quantiles and two read thresholds passed.")


if __name__=="__main__":
    main()
