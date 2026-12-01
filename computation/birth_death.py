"""Exact endpoint likelihood and its derivative for a selected lineage with deaths."""

from collections import defaultdict
from fractions import Fraction as F

from selection import np_power, read_kernel


def solve(matrix, rhs):
    """Rational Gaussian elimination for a nonsingular transient generator."""
    rows = [dict(row) for row in matrix]
    y = list(rhs)
    for i, row in enumerate(rows):
        pivot = row[i]
        for j in range(i+1, len(y)):
            entry = rows[j].pop(i, 0)
            if not entry:
                continue
            mult = entry/pivot
            for k, val in row.items():
                if k > i:
                    rows[j][k] = rows[j].get(k, 0) - mult*val
            y[j] -= mult*y[i]
    for i in reversed(range(len(y))):
        y[i] = (y[i]-sum(v*y[k] for k,v in rows[i].items() if k > i))/rows[i][i]
    return y


def conditional_endpoint(n, k, death, advantage=0):
    """Return success mass and conditional law and derivative in s, given (k,1)."""
    d, s = F(death), F(advantage)
    if not 2 <= k < n or d < 0 or s <= -1:
        raise ValueError("require 2 <= k < N, d >= 0 and s > -1")
    states = [(z,x) for z in range(1,n) for x in range(z+1)]
    index = {state: j for j, state in enumerate(states)}
    mat = [defaultdict(F) for _ in states]
    deriv = [defaultdict(F) for _ in states]
    boundary = []
    for i, (z,x) in enumerate(states):
        events = [((z+1,x+1), (1+s)*x, x), ((z+1,x), z-x, 0),
                  ((z-1,x-1), d*x, 0), ((z-1,x), d*(z-x), 0)]
        for target, rate, dr in events:
            if not rate:
                continue
            mat[i][i] += rate
            deriv[i][i] += dr
            if target[0] == n:
                boundary.append((i,target[1],rate,dr))
            elif target[0]:
                j = index[target]
                mat[j][i] -= rate
                deriv[j][i] -= dr
    occupancy = solve(mat, [F(st == (k,1)) for st in states])
    slope = solve(mat, [-sum(v*occupancy[j] for j,v in row.items()) for row in deriv])
    mass, delta = [F(0)]*(n+1), [F(0)]*(n+1)
    for i,x,rate,dr in boundary:
        mass[x] += occupancy[i]*rate
        delta[x] += slope[i]*rate + occupancy[i]*dr
    success, ds = sum(mass), sum(delta)
    return success, [p/success for p in mass], [(v-p*ds/success)/success for p,v in zip(mass,delta)]


def observed(n, k, m, depth, death, advantage=0):
    success, law, derivative = conditional_endpoint(n,k,death,advantage)
    kernel = read_kernel(n,m,depth)
    mass, slope = [F(0)]*(depth+1), [F(0)]*(depth+1)
    for x,(p,v) in enumerate(zip(law,derivative)):
        for y,w in enumerate(kernel(x)):
            mass[y] += p*w
            slope[y] += v*w
    info = sum((v*v/p for p,v in zip(mass,slope) if p), F(0))
    return success, mass, info


if __name__ == "__main__":
    design = (12,4,6,4,F(1,4))
    h0, q0, info = observed(*design)
    h1, q1, _ = observed(*design,advantage=1)
    print(f"hit_at_null={float(h0):.9f} hit_at_alternative={float(h1):.9f}")
    print(f"read_information={float(info):.9f} "
          f"NP_power_R8={float(np_power(q0,q1,8,F(1,20))):.9f}")
