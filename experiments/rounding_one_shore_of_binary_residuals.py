"""Derandomize exact best responses to independent fair bits on a signed bipartite graph."""

from functools import cache
from fractions import Fraction
from math import comb


@cache
def _absolute_binomial(degree, center):
    return Fraction(sum(comb(degree, k)*abs(k-center) for k in range(degree+1)), 1 << degree)


def _mean(fixed_zero, fixed_one, unknown_zero, unknown_one):
    # A positive right literal, when active, charges the zero assignment.
    degree = unknown_zero + unknown_one
    delta = _absolute_binomial(degree, unknown_one+fixed_one-fixed_zero)
    return (Fraction(2*(fixed_zero+fixed_one)+degree, 2) - delta)/2


def degree_bound(edges, degree):
    if degree <= 0:
        if edges:
            raise ValueError("positive edge count requires a positive maximum degree")
        return Fraction(0)
    return Fraction(edges, 4)*(1-Fraction(comb(degree-1,(degree-1)//2),1 << (degree-1)))


def round_shore(rows):
    """Rows give ordered left and right signed literals. Return a site assignment and exact initial mean."""
    incident = {}
    states = {}
    pairs = set()
    for left, right in rows:
        i, j = abs(left), abs(right)
        if not i or not j or (i,j) in pairs:
            raise ValueError("expected distinct nonzero sites and simple binary edges")
        pairs.add((i,j))
        incident.setdefault(i, []).append((j, int(left < 0), int(right < 0)))
        states.setdefault(j, [0, 0, 0, 0])[2+int(right < 0)] += 1
    if set(incident) & set(states):
        raise ValueError("left and right names must be disjoint")
    initial = sum((_mean(*s) for s in states.values()), Fraction())
    assignment = {}
    for i, neighbors in sorted(incident.items()):
        costs = [Fraction(), Fraction()]
        for j, blocked, direction in neighbors:
            state = states[j]
            state[2+direction] -= 1
            base = _mean(*state)
            state[direction] += 1
            costs[blocked] += _mean(*state) - base
            state[direction] -= 1
        bit = int(costs[1] < costs[0])
        assignment[i] = bit
        for j, blocked, direction in neighbors:
            if bit == blocked:
                states[j][direction] += 1
    for j, (zero, one, p, q) in states.items():
        assert p == q == 0
        assignment[j] = int(one < zero)
    return assignment, initial
