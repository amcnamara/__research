"""Two ordered deletion trees on one graph, with activities 3/4 and t.

Enclose (low reference odds, high comparison odds) and its reverse together.
Every operation used for the uniform envelope is integer or rational.
"""

from fractions import Fraction as F
from itertools import product
from math import comb

import networkx as nx

from check_correlated_parity_intervals_on_degree_six_graphs import maximal_intervals


D = 512
DEPTH = 24
LIMITS = (124, 132, 139, 147, 155, 163, 170, 177)


def rows(x, y, children, degree):
    # x is the scaled activity for a lower estimate, y for an upper.
    # The child's lower endpoint is at y, upper at x.
    partial = [(x, y)]
    yield partial
    for _ in range(degree):
        partial = list(maximal_intervals(
            (l*D//(D+b), (u*D+D+a-1)//(D+a))
            for (l, u), (a, b) in product(partial, children)))
        yield partial


def frontier(t):
    assert (D*t).denominator == 1
    w, v = 3*D//4, int(D*t)
    forward, reverse = [(0, v)], [(0, w)]
    for _ in range(DEPTH-1):
        left = list(maximal_intervals(p for row in rows(w, v, reverse, 5) for p in row))
        right = list(maximal_intervals(p for row in rows(v, w, forward, 5) for p in row))
        forward, reverse = left, right
    return list(rows(w, v, reverse, 6))


def constants(t):
    c = t/(1+t)
    a = (1-(1-c)**6)/(6*c)
    return c, a, 1/(1/c+6*a), F(3, 25)


def residual(t, d, lo, hi):
    c, a, A, B = constants(t)
    return A-B + (1-A*(1/c+a*d))*hi - (1-B*(F(7, 3)+d))*lo


def uniform():
    total = F(0)
    for j, cap in enumerate(LIMITS, 25):
        t = F(j, 32)
        fr = frontier(t)
        largest = max((residual(t, d, F(l, D+l), F(u, D+u)), d, l, u)
                      for d, row in enumerate(fr) for l, u in row)
        assert 1000*largest[0] < cap
        total += F(cap, 1000*(j-1))
        print("t, final intervals, maximum, witness", t, sum(map(len, fr)), *largest)
    y = F(45, 1000)
    assert total == F(3222702893, 73628100000) < y-y*y/2
    print("total log correction below", total, "multiplicative factor", 1+y)


def occupancy(g, t):
    poly = [0]*(len(g)+1)
    counts = [[0]*(len(g)+1) for _ in g]
    for word in range(1 << len(g)):
        if any(((word >> u) & (word >> v)) & 1 for u,v in g.edges):
            continue
        k = word.bit_count()
        poly[k] += 1
        for v in g:
            counts[v][k] += (word >> v) & 1
    z = sum(x*t**i for i,x in enumerate(poly))
    return [sum(x*t**i for i,x in enumerate(row))/z for row in counts]


def independent_checks():
    tests = stars = 0
    for g in nx.graph_atlas_g():
        if not g or len(g) > 6:
            continue
        q = occupancy(g, F(3,4))
        for j, cap in enumerate(LIMITS, 25):
            t = F(j, 32)
            p = occupancy(g, t)
            c, a, _, _ = constants(t)
            for v in g:
                assert p[v]/c + a*sum(p[u] for u in g[v]) <= 1
                assert q[v]*F(7,3) + sum(q[u] for u in g[v]) >= 1
                assert residual(t, g.degree(v), q[v], p[v]) <= F(cap,1000)
                stars += 1
            assert sum(p)-sum(q) <= F(cap,1000)*len(g)
            tests += 1
    # All upper cutoffs in the downward-closed rank comparison on six names.
    for j in range(25,33):
        t = F(j, 32)
        _, a, _, _ = constants(t)
        for d in range(1,7):
            z = e = F(0)
            for k in range(1, d+1):
                z += comb(d,k)*t**k
                e += k*comb(d,k)*t**k
                assert a*e <= z
    print("atlas laws and neighborhoods",tests,stars)


if __name__ == "__main__":
    uniform()
    independent_checks()
