"""Certified distribution of J¹ from two detected/sampled cells at a size hitting time."""

import argparse
from bisect import bisect_left
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, comb, gcd, lcm
from pathlib import Path
import subprocess
import sys
import tempfile

from finite_types import Model
from finite_law import interval_text


def read_detection(reads, probability, threshold=1):
    """Correct clone call probability for an independent per-cell binomial read model."""
    probability=Q(probability)
    if reads < 0 or threshold < 0 or not 0 <= probability <= 1:
        raise ValueError("read count and threshold must be nonnegative and success probability in [0,1]")
    return sum((comb(reads,k)*probability**k*(1-probability)**(reads-k)
                for k in range(threshold,reads+1)),Q(0))


@contextmanager
def compiled_solver():
    with tempfile.TemporaryDirectory() as tmp:
        executable = Path(tmp) / "pair_counts"
        subprocess.run(["c++", "-O3", "-std=c++17", str(Path(__file__).with_name("pair_counts.cpp")),
                        "-o", str(executable)], check=True)
        yield executable


@dataclass(frozen=True)
class Law:
    grid: tuple
    lower: tuple
    hit: tuple
    states: int
    peak: int
    bits: int

    @property
    def residual(self):
        return 1 - sum(self.lower)

    def cdf(self):
        result = []
        running = Q(0)
        for t, mass in zip(self.grid, self.lower):
            running += mass
            result.append((Q(1), Q(1)) if t == 1 else (running, running+self.residual))
        return result

    def quantile(self, probability):
        """Generalised inverse CDF of the continuous score, bracketed by grid endpoints."""
        probability = Q(probability)
        if not 0 < probability <= 1:
            raise ValueError("quantile level must be in (0,1]")
        cdf = self.cdf()
        left = next(i for i, (_,hi) in enumerate(cdf) if hi >= probability)
        right = next(i for i, (lo,_) in enumerate(cdf) if lo >= probability)
        previous = self.grid[left-1] if left else Q(0)
        lower = Q(2, ceil(2/previous)-1) if previous else Q(0)
        last = self.grid[right]
        upper = Q(2, ceil(2/last)) if last else Q(0)
        return lower, upper

    def tail(self):
        """Bounds on P(J > t) at the reported thresholds."""
        return [(1-hi,1-lo) for lo,hi in self.cdf()]


def rate_rows(model):
    rows = []
    for b,d,u,probs in zip(model.birth, model.death, model.mutation, model.transition):
        rows.append([b*(1-u), d, *(b*u*p for p in probs)])
    denominator = lcm(*(x.denominator for row in rows for x in row))
    integers = [[int(denominator*x) for x in row] for row in rows]
    divisor = gcd(*(x for row in integers for x in row))
    return [[x//divisor for x in row] for row in integers]


def solve(executable, model, cells, steps, detection, grid, founder=0, bits=49):
    """Joint endpoint-bin lower masses normalised by an upper bound on eventual hitting."""
    grid = tuple(map(Q, grid))
    detection = tuple(map(Q, detection))
    k = len(model.birth)
    if (cells < 2 or steps < 0 or not 0 <= founder < k or not model.birth[founder]
            or len(detection) != k or not 0 <= min(detection) <= max(detection) <= 1):
        raise ValueError("invalid target, cutoff, founder or detection probabilities")
    if len(grid)<2 or grid[0] != 0 or grid[-1] != 1 or any(a >= b for a,b in zip(grid,grid[1:])):
        raise ValueError("use a strictly increasing grid from 0 to 1")
    # d >= ceil(2/first positive threshold) gives the same bin for every
    # positive numerator-2 score, even if the true history is much deeper.
    depth = ceil(2 / grid[1])
    maxcells = cells*(cells-1)
    bits = min(bits, ((2**64-1)//maxcells).bit_length()-1)
    rows = rate_rows(model)
    width = (4*k*k+k)*(depth+1)+1
    if (not 0 <= bits < 64 or max(sum(row) for row in rows)*cells >= 2**64
            or width >= 2**31 or comb(cells+k-1,k) >= 2**31
            or steps >= 2**31 or 2*depth+1 >= 2**31):
        raise ValueError("requested input exceeds the integer representation")
    arguments = [cells, steps, k, depth, founder, bits, *(v for row in rows for v in row)]
    output = subprocess.run([str(executable)], input=" ".join(map(str,arguments)),
                            text=True, capture_output=True, check=True).stdout.splitlines()
    states, peak, scale, fail, success = map(int,output[0].split())
    divisor = scale * maxcells
    bins = [Q(0) for _ in grid]
    for line in output[1:]:
        i,j,rel,d,w = map(int,line.split())
        mass = Q(w,divisor)
        if rel == 3:
            captured = mass*detection[i]*detection[j]
            bins[bisect_left(grid,Q(2,d))] += captured
            mass -= captured
        bins[0] += mass
    hit_low, hit_high = max(Q(success,scale),sum(bins)), 1-Q(fail,scale)
    # A positive-rate founder can reach any finite N (by repeated births
    # while all cells remain alive). The exact hitting probability is positive.
    assert 0 <= hit_low <= hit_high <= 1 and hit_high > 0
    return Law(grid, tuple(w / hit_high for w in bins), (hit_low,hit_high), states, peak, bits)


def rank_test(null, alt, level):
    """Randomised NP boundary on two lists of *sub*probabilities."""
    level = Q(level)
    order = sorted(range(len(null)),key=lambda i:(not null[i], alt[i]/null[i] if null[i] else alt[i]),
                   reverse=True)
    left = level
    rule = [Q(0)]*len(null)
    for i in order:
        if not alt[i]:
            continue
        if not null[i]:
            rule[i] = Q(1)
        else:
            rule[i] = min(Q(1), left/null[i])
        left -= rule[i]*null[i]
    return rule


def repeated(p, count):
    """Multinomial count outcomes for independent tumours, including lower masses only."""
    if count == 0:
        return [Q(1)]
    if len(p) == 1:
        return [p[0]**count]
    output = []
    for j in range(count+1):
        weight=comb(count,j)*p[0]**j
        output.extend(weight*x for x in repeated(p[1:],count-j))
    return output


def power_bounds(null, alternative, alpha=Q(1,20), repeats=1):
    """Bounds on optimal power for reported bins and independent tumours."""
    alpha = Q(alpha)
    if null.grid != alternative.grid or not 0 <= alpha <= 1 or repeats < 1:
        raise ValueError("require matching bins, a valid alpha and positive repeats")
    p, q = repeated(null.lower,repeats), repeated(alternative.lower,repeats)
    e0,e1 = 1-sum(p),1-sum(q)
    phi = rank_test(p,q,alpha)
    detected = sum(v*w for v,w in zip(phi,q))
    charge = sum(v*w for v,w in zip(phi,p)) + e0*max(phi)
    factor = min(1,alpha/charge) if charge else 1
    return max(alpha,factor*detected), min(1,detected+e1)


def full_power_bounds(null, alternative, alpha=Q(1,20), repeats=1):
    """Optimal power with the exact real score, including any precision lost by binning."""
    lo,hi=power_bounds(null,alternative,alpha,repeats)
    # All positive scores are 2/d. Outside ambiguous bins, the bin itself
    # determines the exact score. A full-score rule set to zero whenever an
    # ambiguous bin occurs gives a feasible binned rule at the same level.
    singleton=alternative.lower[0]
    for i in range(1,len(alternative.grid)):
        a,b=alternative.grid[i-1:i+1]
        if a and ceil(2/a)-ceil(2/b) <= 1:
            singleton+=alternative.lower[i]
    return lo,min(1,hi+1-singleton**repeats)


def example_model(cells, relative_birth, mutant_death=Q(1,5)):
    # All clones, including mutant types, can mutate again.
    return Model([1,relative_birth],[Q(1,5),mutant_death],Q(1,cells),
                 [[Q(1,2),Q(1,2)],[Q(1,3),Q(2,3)]])


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cells",type=int,default=24)
    parser.add_argument("--steps",type=int,default=100)
    parser.add_argument("--alternative-birth",type=Q,default=Q(2))
    parser.add_argument("--repeats",type=int,default=8)
    args=parser.parse_args()
    grid=(0,Q(1,2),Q(2,3),1)
    detection=(Q(9,10),Q(3,4))
    results=[]
    with compiled_solver() as exe:
        for birth, death in ((Q(1),Q(1,5)),(args.alternative_birth,Q(1,3))):
            law=solve(exe,example_model(args.cells,birth,death),args.cells,args.steps,detection,grid)
            results.append(law)
            print(f"birth={birth} reachable_vectors={law.states} peak_vectors={law.peak} grid={grid}")
            print(f"h={interval_text(*law.hit)} conditional_residual={interval_text(law.residual,law.residual)}")
            for t,bracket in zip(grid,law.cdf()):
                print(f"F({t})={interval_text(*bracket)}")
            print(f"q(0.5)={interval_text(*law.quantile(Q(1,2)))}")
            print(f"q(0.999)={interval_text(*law.quantile(Q(999,1000)))}")
        print(f"optimal_binned_power(alpha=0.05,R={args.repeats})="
              f"{interval_text(*power_bounds(*results,repeats=args.repeats))}")
        print(f"optimal_full_score_power(alpha=0.05,R={args.repeats})="
              f"{interval_text(*full_power_bounds(*results,repeats=args.repeats))}")
