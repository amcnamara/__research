"""Signed quartet sums and the exact probability of a usable uniform dual sample."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod


def quartet_value(mask, charge, theta):
    """Value and activity derivative after summing this mask and its complement."""
    k = mask.bit_count()
    sign = (-1) ** ((mask & charge).bit_count() % 2)
    relative = (-1) ** (charge.bit_count() % 2)
    value = theta**k + relative * theta**(4-k)
    slope = k * theta**(k-1) if k else 0
    if k != 4:
        slope += relative * (4-k) * theta**(3-k)
    return sign * value, sign * slope


def signed_pair(masks, charges, rho):
    """Unnormalized denominator and wrong-row numerator on a shared quotient draw."""
    theta = (1-rho) / (1+rho)
    total, derivative = 1, 0
    for mask, charge in zip(masks, charges, strict=True):
        value, slope = quartet_value(mask, charge, theta)
        total, derivative = total * value, derivative * value + total * slope
    rows = 4 * len(charges)
    return total, rho * (total/(1+rho) - 2*derivative/(rows*(1+rho)**2))


def wire_neighbors(gates):
    """Incident gate set of every nonreference wire, with repeated contacts identified."""
    incident = defaultdict(set)
    for g, (x, y, z, _) in enumerate(gates):
        for wire in {x, y, z} - {0}:
            incident[wire].add(g)
    return dict(incident)


def subsets(items):
    items = tuple(items)
    for k in range(len(items)+1):
        for choice in combinations(items, k):
            yield frozenset(choice)


def star_sum(gates, retired, required=()):
    """Sum 256^(-|S|) times two per retired wire whose whole neighborhood is in S."""
    total = Fraction()
    required = frozenset(required)
    for extra in subsets(set(gates) - required):
        selected = required | extra
        bonuses = sum(neighbors <= selected for neighbors in retired)
        total += Fraction(1 << bonuses, 256**len(selected))
    return total


def support_probability(gates):
    """Exact for any robust circuit, exponential in the number of gates."""
    incident = wire_neighbors(gates)
    return star_sum(range(len(gates)), incident.values()) / (1 << len(gates))


def support_bases(lift):
    """Fixed-old-variable formula. Repeating the same clauses t times gives sum(base**t)."""
    incident = wire_neighbors(lift.gates)
    variables = set(lift.variables)
    private = {w: s for w, s in incident.items() if w not in variables}
    clauses = [frozenset(range(a, b)) for a, b in lift.clause_gates]
    by_clause = [[s for s in private.values() if s <= gates] for gates in clauses]
    if sum(map(len, by_clause)) != len(private):
        raise ValueError("each private wire must belong to just one clause")
    bases = []
    for marked in subsets(lift.variables):
        forced = set().union(*(incident[w] for w in marked))
        factors = (star_sum(gates, retired, gates & forced)
                   for gates, retired in zip(clauses, by_clause, strict=True))
        bases.append(prod(factors) / (1 << len(lift.gates)))
    return bases
