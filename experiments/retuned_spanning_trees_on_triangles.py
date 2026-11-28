"""Exact Hellinger and importance checks for tree proposals on equality triangles."""

from fractions import Fraction as F
from itertools import product
from math import prod

from sampler_local_views import clause_fails, signed_clauses


def chain(k):
    triangles = [((3*i, 3*i+1), (3*i+1, 3*i+2), (3*i+2, 3*i)) for i in range(k)]
    bridges = [(3*i+2, 3*i+3) for i in range(k-1)]
    return triangles, bridges


def optimal_affinity_tests():
    vectors = [(0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (1, 4), (2, 5)]
    tests = 0
    for r in (F(1, 7), F(1, 4), F(1, 2), F(2, 3), F(4, 5)):
        t = r/(1+r-r*r)
        z = 1+3*t*t
        best = (1+t*r)**2/z
        assert best*(1-best) == (t*(1-t)/z)**2 and F(1, 2) < best < 1
        if t == F(2, 5):
            assert best == F(36, 37)
        choices = vectors + [(r.denominator, r.numerator)]
        for (a, b), (c, d) in product(choices, repeat=2):
            value = (a*c+t*(a*d+b*c+b*d))**2/(z*(a*a+b*b)*(c*c+d*d))
            assert value <= best
            assert (value == best) == (b == r*a and d == r*c)
            tests += 1
    return tests


def second_moment_tests():
    odds = [F(i, 6) for i in range(1, 13)]
    tests = 0
    for optimum in odds[:5]:
        fourth_power = optimum**3/(1+optimum-optimum**2)
        def scaled_cost(x, y):
            return (1+x)*(1+y)*(1+fourth_power*(1/x+1/y+1/(x*y)))
        best = scaled_cost(optimum, optimum)
        for x, y in product(odds, repeat=2):
            value = scaled_cost(x, y)
            assert value >= best and (value == best) == (x == y == optimum)
            tests += 1
    return tests


def mismatch(word, edge):
    i, j = edge
    return ((word >> i) ^ (word >> j)) & 1


def check_chain(k):
    t, r = F(2, 5), F(1, 2)
    z = 1+3*t*t
    triangles, bridges = chain(k)
    edges = [edge for block in triangles for edge in block] + bridges
    clauses = list(signed_clauses(edges, 0))
    assert len(clauses) == 8*k-2
    words = range(1 << (3*k))
    losses = [sum(clause_fails(w, c) for c in clauses) for w in words]
    walls = [[tuple(mismatch(w, e) for e in block) for block in triangles] for w in words]
    changes = [sum(mismatch(w, e) for e in bridges) for w in words]
    weights = [t**v for v in losses]
    zp = sum(weights)
    assert zp == 2*z**k*(1+t)**(k-1)
    gate = 4*t*t/z
    for w in words:
        assert losses[w] == changes[w] + sum(map(sum, walls[w]))
        block_law = prod((1-gate if not any(block) else 0) + gate/4 for block in walls[w])
        assert block_law*t**changes[w]/(2*(1+t)**(k-1)) == weights[w]/zp

    proposals = []
    for deletion in product(range(3), repeat=k):
        zq = 2*(1+r*r)**(2*k)*(1+t)**(k-1)
        mass, overlap = [], 0
        for w in words:
            retained = sum(sum(block)-block[omit] for block, omit in zip(walls[w], deletion))
            mass.append(t**changes[w]*r**(2*retained)/zq)
            overlap += t**((losses[w]+changes[w])//2)*r**retained
        assert sum(mass) == 1
        assert overlap**2/(zp*zq) == F(36, 37)**k
        one = (1+r*r)**2*(1+2*t**4/r**2+t**4/r**4)/z**2
        assert sum((a/zp)**2/q for a, q in zip(weights, mass)) == one**k
        proposals.append(mass)
    # A shared deletion choice across every triangle versus independent local choices.
    mixed = [(proposals[0][w]+proposals[-1][w])/2 for w in words]
    assert sum((a/zp)**2/q for a, q in zip(weights, mixed)) >= F(37, 36)**k/2
    return len(words)*len(proposals)


if __name__ == "__main__":
    print("Exact product-affinity comparisons:", optimal_affinity_tests())
    print("Single-tree second-moment comparisons:", second_moment_tests())
    print("Labelled tree and source-word comparisons:", sum(check_chain(k) for k in (1, 2, 3)))
