"""Check observational equivalence of stopped, two-type birth-death chains."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product


def transitions(state, birth, death, u, cross, marked):
    """Emit named rates. cross[i] is the heterotypic fraction among mutants."""
    rates = defaultdict(F)
    for i, count in enumerate(state):
        if count == 0:
            continue
        reduced = list(state)
        reduced[i] -= 1
        rates[("death", i, i), tuple(reduced)] += count * death[i]
        parts = (
            ("inherited", i, 1-u[i]),
            ("mutation", i, u[i] * (1-cross[i])),
            ("mutation", 1-i, u[i] * cross[i]),
        )
        for tag, child, probability in parts:
            after = list(state)
            after[child] += 1
            key = (tag if marked else "birth", i, child)
            rates[key, tuple(after)] += count * birth[i] * probability
    return rates


def solve(rows):
    """Small independent dense rational solve of a transient Dirichlet problem."""
    n = len(rows)
    for column in range(n):
        pivot = next(i for i in range(column, n) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [value / divisor for value in rows[column]]
        for i in range(n):
            if i != column and rows[i][column]:
                factor = rows[i][column]
                rows[i] = [v - factor*w for v, w in zip(rows[i], rows[column])]
    return [row[-1] for row in rows]


def experiment(target, birth, death, u=(F(1, 2),)*2, cross=(F(1, 2),)*2,
               marked=True):
    states = [(i, n-i) for n in range(1, target) for i in range(n+1)]
    index = {state: i for i, state in enumerate(states)}
    moves = [transitions(state, birth, death, u, cross, marked) for state in states]
    rows = [[F(0)] * (len(states)+1) for _ in states]
    for i, rates in enumerate(moves):
        rows[i][i] = sum(rates.values())
        for (_, after), rate in rates.items():
            if sum(after) == target:
                rows[i][-1] += rate
            elif sum(after):
                rows[i][index[after]] -= rate
    h = dict(zip(states, solve(rows)))
    order = []
    clocks = []
    for state, rates in zip(states, moves):
        total_rate = sum(rates.values())
        clocks.append(total_rate)
        jumps = []
        for (event, after), rate in sorted(rates.items()):
            after_hit = F(1) if sum(after) == target else h.get(after, F(0))
            jumps.append((event, rate*after_hit / (total_rate*h[state])))
        assert sum(p for _, p in jumps) == 1
        order.append(tuple(jumps))
    return (tuple(order), tuple(clocks)), tuple(order), h[(1, 0)]


def equivalent(left, right, with_clocks):
    b, d = left
    bp, dp = right
    candidates = [(b, d)]
    if F(d[0], b[0]) == F(d[1], b[1]):
        candidates.append((d, b))
    for first, second in candidates:
        scale = F(1) if with_clocks else F(bp[0], first[0])
        if all(scale*x == y for x, y in zip(first+second, bp+dp)):
            return True
    return False


def check_first_mutation_times():
    """Differentiate the finite chain's marked-event subdistribution at zero."""
    cases = 0
    for target, birth, death, u in product(
        (4, 5, 6, 7), (F(1), F(3, 2)), (F(1), F(2)), (F(1, 3), F(3, 4))
    ):
        rate = birth * u
        clonal = birth - rate
        # The marked event is observed also at the birth that reaches target.
        derivative = [F(0)] + [n * rate for n in range(1, target)] + [F(0)]
        at_origin = [derivative[1]]
        for _ in range(2):
            derivative = [F(0)] + [
                n * (clonal * derivative[n + 1] + death * derivative[n - 1]
                     - (birth + death) * derivative[n])
                for n in range(1, target)
            ] + [F(0)]
            at_origin.append(derivative[1])
        first, second, third = at_origin
        a = second / first
        recovered_clonal = (a*a*first - third) / (2*first*first)
        recovered_birth = first + recovered_clonal
        assert (recovered_birth, recovered_clonal - first - a,
                first / recovered_birth) == (birth, death, u)
        cases += 1
    print(f"Verified first-mutation time inversion in {cases} finite chains.")


def main():
    check_first_mutation_times()
    params = [(p[:2], p[2:]) for p in product((1, 2, 3), repeat=4)]
    for n in (3, 4):
        laws = {p: experiment(n, *p) for p in params}
        for p, q in combinations(params, 2):
            for idx, clocks in enumerate((True, False)):
                assert (laws[p][idx] == laws[q][idx]) == equivalent(p, q, clocks)
        print(f"N={n}: all {len(params)*(len(params)-1)//2} parameter pairs "
              "satisfy both the timed and untimed equivalence criteria.")

    one = experiment(4, (2, 4), (1, 2))
    two = experiment(4, (1, 2), (2, 4))
    assert one[:2] == two[:2]
    assert (one[2], two[2]) == (F(8, 15), F(1, 15))
    for marked in (False, True):
        one = experiment(4, (2, 3), (1, 2), marked=marked)
        two = experiment(4, (2, 3), (1, 2), (F(3,4),)*2, (F(1,3),)*2,
                         marked=marked)
        assert (one == two) is (not marked)
    print("Verified the distinct 8/15 and 1/15 success rates and exact "
          "equivalence after concealing same-type mutation marks.")


if __name__ == "__main__":
    main()
