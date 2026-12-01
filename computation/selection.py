"""Exact discrete laws, local information and NP power for a marked clone.

One mutant appears at cell count k. Other cells give birth at rate b,
the mutant lineage at b*(1+s). Stop at N, sample m distinct cells, and
take D independent, error-free marker reads from the sampled pool.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import comb


def endpoint(n, k, advantage):
    s = F(advantage)
    if not 2 <= k < n or s <= -1:
        raise ValueError("require 2 <= k < N and s > -1")
    law = {1: F(1)}
    for size in range(k, n):
        following = defaultdict(F)
        for x, mass in law.items():
            p = (1+s)*x / (size+s*x)
            following[x+1] += mass*p
            following[x] += mass*(1-p)
        law = following
    return dict(law)


def read_kernel(n, m, depth):
    if not 1 <= m <= n or depth < 0:
        raise ValueError("require 1 <= m <= N and D >= 0")
    denominator = comb(n, m)
    reads = [[F(comb(depth, y) * h**y * (m-h)**(depth-y), m**depth)
              for y in range(depth+1)] for h in range(m+1)]

    def given_x(x):
        row = [F(0)] * (depth+1)
        for h in range(max(0, m-(n-x)), min(m, x)+1):
            w = F(comb(x, h) * comb(n-x, m-h), denominator)
            for y, value in enumerate(reads[h]):
                row[y] += w*value
        return row
    return given_x


def observed_law(n, k, m, depth, advantage):
    kernel = read_kernel(n, m, depth)
    law = [F(0)] * (depth+1)
    for x, mass in endpoint(n, k, advantage).items():
        for y, prob in enumerate(kernel(x)):
            law[y] += mass*prob
    return law


def information(n, k, m, depth):
    null = endpoint(n, k, 0)
    kernel = read_kernel(n, m, depth)
    length = n-k
    harmonic = sum((F(1, size) for size in range(k, n)), F(0))
    mass, derivative = [F(0)] * (depth+1), [F(0)] * (depth+1)
    for x, prob in null.items():
        score = F(k, length) * harmonic * (x-F(n, k))
        for y, weight in enumerate(kernel(x)):
            mass[y] += prob*weight
            derivative[y] += prob*weight*score
    return {
        "clock_path": F(length, k),
        "jump_path": F(k-1, k*(k+1)) * (length+harmonic),
        "endpoint": F(n*(k-1), length*(k+1)) * harmonic**2,
        "reads": sum((d*d/p for d, p in zip(derivative, mass) if p), F(0)),
        "balance": F(0),
    }


def np_power(null, alternative, replicates, alpha):
    """Exact optimal size-alpha power; this finite convolution suits small R."""
    alpha = F(alpha)
    if replicates < 0 or not 0 <= alpha <= 1:
        raise ValueError("invalid replicate count or size")
    if len(null) != len(alternative) or sum(null) != 1 or sum(alternative) != 1:
        raise ValueError("expected two probability vectors on the same support")
    # Only null-supported outcomes need sorting; the remaining ones cost no size.
    ratios = defaultdict(F)
    for p, q in zip(null, alternative):
        if p:
            ratios[q/p] += p
    joint = {F(1): F(1)}
    for _ in range(replicates):
        combined = defaultdict(F)
        for a, mass in joint.items():
            for b, probability in ratios.items():
                combined[a*b] += mass*probability
        joint = combined
    power = 1 - sum(r*p for r, p in joint.items())
    remaining = alpha
    for ratio in sorted(joint, reverse=True):
        portion = min(remaining, joint[ratio])
        power += portion*ratio
        remaining -= portion
        if not remaining:
            break
    return power


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=12)
    parser.add_argument("--appearance", type=int, default=4)
    parser.add_argument("--sample", type=int, default=6)
    parser.add_argument("--depth", type=int, default=4)
    parser.add_argument("--advantage", type=F, default=F(1))
    parser.add_argument("--replicates", type=int, default=8)
    parser.add_argument("--alpha", type=F, default=F(1, 20))
    args = parser.parse_args()
    design = (args.cells, args.appearance, args.sample, args.depth)
    for name, value in information(*design).items():
        print(f"information_{name}={float(value):.9f}")
    null = observed_law(*design, 0)
    alt = observed_law(*design, args.advantage)
    power = np_power(null, alt, args.replicates, args.alpha)
    print(f"optimal_read_power={float(power):.9f}")
