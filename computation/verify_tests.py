"""Check information against labelled-colour histories and read kernels against sampling."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb

from birth_death import conditional_endpoint, observed
from fork_test import conditional_counts, similar_power
from selection import endpoint, information, np_power, read_kernel


def history_check(n, k):
    null = [F(0)]*(n+1)
    slope = null.copy()
    info = F(0)
    for colours in product((0, 1), repeat=n-k):
        x, path, score = 1, F(1), F(0)
        for size, mark in enumerate(colours, k):
            p = F(x, size)
            path *= p if mark else 1-p
            score += mark-p
            x += mark
        null[x] += path
        slope[x] += path*score
        info += path*score**2
    stats = information(n, k, n//2, 3)
    assert stats["jump_path"] == info
    assert stats["endpoint"] == sum(v*v/p for v, p in zip(slope, null) if p)
    assert (F(1), null, slope) == conditional_endpoint(n, k, 0)
    for s in (F(-1, 2), F(1, 3), F(1)):
        direct = endpoint(n, k, s)
        h, law, _ = conditional_endpoint(n, k, 0, s)
        assert h == 1 and law == [direct.get(x, 0) for x in range(n+1)]


def sample_check(n, m, depth):
    kernel = read_kernel(n, m, depth)
    for x in range(n+1):
        result = [F(0)]*(depth+1)
        weight = F(1, comb(n, m)*m**depth)
        for pool in combinations(range(n), m):
            for reads in product(pool, repeat=depth):
                result[sum(j < x for j in reads)] += weight
        assert result == kernel(x)


def check_power():
    null = [F(1, 2), F(1, 3), F(1, 6)]
    alt = [F(0), F(1, 3), F(2, 3)]
    outcomes = []
    for items in product(range(3), repeat=4):
        p = q = F(1)
        for i in items:
            p *= null[i]
            q *= alt[i]
        outcomes.append((q/p,p,q))
    remaining, power = F(1, 10), F(0)
    for _,p,q in sorted(outcomes, reverse=True):
        portion = min(remaining / p, 1)
        power += portion*q
        remaining -= portion*p
    assert power == np_power(null, alt, 4, F(1, 10))
    assert np_power([F(1),F(0)], [F(1, 2),F(1, 2)], 2, F(1, 5)) == F(4, 5)


def check_conditional_forks():
    # Independently enumerate the four possible terminal shapes of each tumour.
    for repeats in (1, 2, 3):
        for u, ratio in ((F(1, 3), F(1)), (F(3, 4), F(2))):
            w = 1/(1+ratio)
            masses = [(1-u)**2, 2*u*(1-u), u*u*(1-w), u*u*w]
            exact = {}
            for outcomes in product(range(4), repeat=repeats):
                marks = sum(min(i, 2) for i in outcomes)
                counts = sum(i >= 2 for i in outcomes), outcomes.count(3)
                p = F(1)
                for i in outcomes:
                    p *= masses[i]
                group = exact.setdefault(marks, {})
                group[counts] = group.get(counts, 0) + p
            for marks, group in exact.items():
                total = sum(group.values())
                assert {k: v/total for k, v in group.items()} == conditional_counts(repeats, marks, w)
            size = F(1, 20)
            assert similar_power(repeats, u, 1, size) == size
            assert similar_power(repeats, u, 2, size) > size


if __name__ == "__main__":
    for n in range(4, 10):
        for k in range(2, n):
            history_check(n, k)
            whole = information(n, k, n, 1)["endpoint"]
            for m, depth in ((1, 4), (n, 1)):
                assert information(n, k, m, depth)["reads"] == whole*F(n-k, n*(k+1))
    for m in (1, 3, 5):
        sample_check(5, m, 3)
    check_power()
    check_conditional_forks()
    # The positive-death null is a simple biased random walk in total size.
    d = F(1, 4)
    h0, q0, i0 = observed(12, 4, 6, 4, d)
    h1, q1, _ = observed(12, 4, 6, 4, d, 1)
    assert h0 == (1-d**4)/(1-d**12) and h1 > h0
    assert sum(q0) == sum(q1) == 1 and i0 > 0
    assert F(428622747,10**9) < np_power(q0, q1, 8, F(1, 20)) < F(428622749,10**9)
    print("27 pure-birth designs: path and endpoint information, two read limits, "
          "and four rates. Finite sampling, product NP, positive death and nuisance-conditioned fork tests passed.")
