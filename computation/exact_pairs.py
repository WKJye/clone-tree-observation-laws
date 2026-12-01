"""Untruncated rational law for the two-cell score on specified CDF thresholds."""

import argparse
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import ceil
from typing import NamedTuple

from observed_pairs import Law, Model, compiled_solver, example_model, solve
from finite_types import hit_probability


SAME, ANCESTOR, DESCENDANT, INCOMPARABLE = range(4)
SINGLE = -1
REVERSE = (SAME, DESCENDANT, ANCESTOR, INCOMPARABLE)
MUTATED = (DESCENDANT, INCOMPARABLE, DESCENDANT, INCOMPARABLE)


class Feature(NamedTuple):
    first: int
    other: int
    relation: int
    depth: int

    def reverse(self):
        return Feature(self.other, self.first, REVERSE[self.relation], self.depth)


def single(kind, depth):
    return Feature(kind, SINGLE, SINGLE, depth)


def lifted_steps(model, cap):
    @lru_cache(maxsize=None)
    def demographic_events(z):
        denominator = sum(n*(b+d) for n,b,d in zip(z,model.birth,model.death))
        events=[]
        for i,n in enumerate(z):
            if not n:
                continue
            for child, mutation, rate in (
                    (i, False, model.birth[i]*(1-model.mutation[i])),
                    *((j,True,model.birth[i]*model.mutation[i]*p)
                      for j,p in enumerate(model.transition[i]))):
                if rate:
                    after=list(z)
                    after[child]+=1
                    events.append((tuple(after),i,child,mutation,rate/denominator))
            after=list(z)
            after[i]-=1
            if any(after):
                events.append((tuple(after),i,SINGLE,False,model.death[i]/denominator))
        return events

    def expand(z, f):
        for after,i,child,mutation,unit in demographic_events(z):
            if child == SINGLE:
                eligible=z[i]-(f.first==i)-(f.other==i)
                if eligible:
                    yield (after,f), eligible*unit
                continue
            yield (after,f), z[i]*unit
            if f.first != i:
                continue
            new_depth=min(cap,f.depth+mutation)
            if f.other == SINGLE:
                yield (after,single(child,new_depth)), unit
                relation=DESCENDANT if mutation else SAME
                new_pair=Feature(child,i,relation,min(cap,2*f.depth+mutation))
            else:
                relation=MUTATED[f.relation] if mutation else f.relation
                new_pair=Feature(child,f.other,relation,new_depth)
            yield (after,new_pair), unit
            yield (after,new_pair.reverse()), unit
    return expand


def reachable_system(model, n, detection, grid, founder):
    cap=ceil(2/grid[1])
    expand=lifted_steps(model,cap)
    start=tuple(int(i==founder) for i in range(len(model.birth)))
    states=[(start,single(founder,0))]
    positions={states[0]:0}
    transitions, boundaries=[],[]
    divisor=n*(n-1)
    for z,f in states:
        transient=defaultdict(Q)
        bins=[Q(0)]*len(grid)
        for (after,g), weight in expand(z,f):
            if sum(after)==n:
                if g.other == SINGLE:
                    continue
                sample=weight/divisor
                if g.relation==INCOMPARABLE:
                    retained=sample*detection[g.first]*detection[g.other]
                    bins[bisect_left(grid,Q(2,g.depth))]+=retained
                    sample-=retained
                bins[0]+=sample
            else:
                target=(after,g)
                if target not in positions:
                    positions[target]=len(states)
                    states.append(target)
                transient[positions[target]]+=weight
        transitions.append(dict(transient))
        boundaries.append(bins)
    return states, transitions, boundaries


def integrated_visits(states, transitions):
    """Sparse Gaussian elimination on (I-T)w=u, with T[target,source]."""
    # Lower-order features only create features of the same or higher order;
    # within one order the capped depth can only increase.
    order=sorted(range(len(states)),key=lambda i:(states[i][1].other!=SINGLE,states[i][1].depth))
    rank={old:new for new,old in enumerate(order)}
    size=len(states)
    matrix=[{i:Q(1)} for i in range(size)]
    for old_src,edges in enumerate(transitions):
        src=rank[old_src]
        for old_dest,coeff in edges.items():
            dest=rank[old_dest]
            row=matrix[dest]
            row[src]=row.get(src,Q(0))-coeff
    column_rows=[set() for _ in range(size)]
    for i,row in enumerate(matrix):
        for k in row:
            if i>k:
                column_rows[k].add(i)
    rhs=[Q(0)]*size
    rhs[rank[0]]=Q(1)
    for i,row in enumerate(matrix):
        pivot=row[i]
        if pivot<=0:
            raise ArithmeticError("expected a positive nonsingular M-matrix pivot")
        right=[(k,v) for k,v in row.items() if k>i]
        for j in column_rows[i]:
            dest=matrix[j]
            multiple=dest.pop(i)/pivot
            for k,v in right:
                if k not in dest and k<j:
                    column_rows[k].add(j)
                dest[k]=dest.get(k,Q(0))-multiple*v
            rhs[j]-=multiple*rhs[i]
    for i in reversed(range(size)):
        row=matrix[i]
        rhs[i]=(rhs[i]-sum(v*rhs[k] for k,v in row.items() if k>i))/row[i]
    return [rhs[rank[old]] for old in range(size)]


@dataclass(frozen=True)
class ExactResult:
    law: Law
    features: int


def exact_pairs(model, cells, detection, grid, founder=0):
    detection,grid=tuple(map(Q,detection)),tuple(map(Q,grid))
    if (cells<2 or not 0<=founder<len(model.birth) or model.birth[founder]==0
            or len(detection)!=len(model.birth) or not all(0<=e<=1 for e in detection)):
        raise ValueError("invalid target, founder or detection model")
    if len(grid)<2 or grid[0]!=0 or grid[-1]!=1 or any(a>=b for a,b in zip(grid,grid[1:])):
        raise ValueError("use a strictly increasing rational grid from 0 to 1")
    states, transitions, boundaries=reachable_system(model,cells,detection,grid,founder)
    visits=integrated_visits(states,transitions)
    bins=[sum(w*rewards[j] for w,rewards in zip(visits,boundaries)) for j in range(len(grid))]
    hit=sum(bins)
    # Every hit has exactly N(N-1) ordered pairs. The sum must reproduce the
    # hitting probability obtained independently without genealogical features.
    assert hit==hit_probability(cells,model,founder)
    law=Law(grid,tuple(x/hit for x in bins),(hit,hit),len({z for z,_ in states}),0,0)
    return ExactResult(law,len(states))


def verify():
    grid=(0,Q(1,3),Q(1,2),Q(2,3),1)
    # The N=3 path decomposition works for all positive birth/death rates.
    for b,d,u,e in ((1,1,Q(1,2),Q(3,4)),(2,1,Q(3,4),Q(4,5)),(1,3,1,1)):
        model=Model([b],[d],u,[[1]])
        law=exact_pairs(model,3,[e],grid).law
        p=Q(b,b+d); v=p*(1-p); x=v*u/(2*(1-v)+v*u)
        mass=Q(u)**2*e**2/6
        assert law.hit==(p**2/(1-v),)*2
        for t,(lo,hi) in zip(grid,law.cdf()):
            expected=1-mass if not t else 1-mass*(1-x**(ceil(1/Q(t))-1))
            assert lo==hi==expected

    with compiled_solver() as exe:
        for n,model in ((3,example_model(3,Q(2),Q(1,3))),
                        (4,Model([2,1],[1,Q(2,3)],[1,Q(2,3)],
                                 [[0,1],[Q(1,2),Q(1,2)]]))):
            detect=(Q(1),Q(4,5))
            exact=exact_pairs(model,n,detect,grid).law
            for steps in (n-1,7,18):
                approx=solve(exe,model,n,steps,detect,grid)
                assert approx.hit[0]<=exact.hit[0]<=approx.hit[1]
                for (lo,hi),(v,w) in zip(approx.cdf(),exact.cdf()):
                    assert v==w and lo<=v<=hi
    print("3 closed-form positive-death laws and 6 two-type cutoff enclosures passed.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells",type=int,default=3)
    parser.add_argument("--verify",action="store_true")
    args=parser.parse_args()
    if args.verify:
        verify()
    else:
        grid=(0,Q(1,2),Q(2,3),1)
        result=exact_pairs(example_model(args.cells,Q(2),Q(1,3)),args.cells,(Q(9,10),Q(3,4)),grid)
        print(f"N={args.cells} count_states={result.law.states} feature_states={result.features} "
              f"hit={result.law.hit[0]}")
        for t,p in zip(grid,result.law.cdf()):
            print(f"F({t})={p[0]}  ({float(p[0]):.12f})")
