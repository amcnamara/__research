"""Exact margin checks for distance-based recovery of signed NAE flips."""

from fractions import Fraction
from itertools import combinations, product

from marked_geodesic_splits import twice_isolation


def squared(x, y):
    return sum((a-b)**2 for a,b in zip(x,y))


def check_projection(points):
    n = len(points)
    d = [[squared(a,b) for b in points] for a in points]
    checked = good = 0
    for s,t in combinations(range(n), 2):
        if d[s][t] == 0:
            continue
        p = [Fraction(d[s][i]+d[s][t]-d[t][i], 2*d[s][t]) for i in range(n)]
        assert p[s] == 0 and p[t] == 1
        cuts = sorted({max(Fraction(0), min(Fraction(1), v)) for v in p})
        for i in range(n):
            for j,k in combinations([v for v in range(n) if v != i], 2):
                lo,hi = sorted([p[j],p[k]])
                excess = max(Fraction(0),lo-p[i],p[i]-hi)
                # Exact squaring of 4*d_st^2*excess^2 <= (a+b)^2-c^2.
                lhs = 4*d[s][t]*excess**2 + d[j][k]-d[i][j]-d[i][k]
                assert lhs <= 0 or lhs**2 <= 4*d[i][j]*d[i][k]
                mass = Fraction(0)
                for left,right in zip(cuts,cuts[1:]):
                    mid = (left+right)/2
                    bits = [p[v] > mid for v in (i,j,k)]
                    if bits[1] == bits[2] != bits[0]:
                        mass += right-left
                assert mass <= excess
                good += not mass
                checked += 1
    return checked,good


def line_metric(n, perturb):
    coords = [(v, perturb[v]) for v in range(n)]
    return [[sum(abs(a-b) for a,b in zip(x,y)) for y in coords] for x in coords]


def check_isolation():
    n = 6
    exact = line_metric(n, [0]*n)
    cut_list = [(0,)+c for c in product(range(2),repeat=n-1) if any(c)]
    raw2 = dict((c,twice_isolation(exact,c)) for c in cut_list)
    count = positive = 0
    for mask in range(1 << n):
        perturbed = line_metric(n, [Fraction((mask>>i)&1, 10) for i in range(n)])
        for cut in cut_list:
            new2 = twice_isolation(perturbed,cut)
            assert abs(new2-raw2[cut]) <= Fraction(2,5)
            if raw2[cut]:
                assert new2 > 0
                positive += 1
            count += 1
    return count,positive


if __name__ == '__main__':
    pts = [(0,0),(2,0),(4,0),(1,1),(1,-2),(3,3),(4,1)]
    print('Projection bounds and zero-measure errors:', check_projection(pts))
    print('Isolation perturbations and retained positive splits:', check_isolation())
