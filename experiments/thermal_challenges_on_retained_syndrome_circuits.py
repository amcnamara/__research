"""Finite positive-temperature probes to a fixed coset of a signed binary row matrix."""

from fractions import Fraction
from math import prod

from canceling_unobserved_star_components_in_activity_polynomials import fundamental, indices
from synthesizing_pauli_clause_updates import parity


def circuit_error_probability(weights, observed, syndrome):
    """Probability the jointly observed errors have odd parity on a single circuit."""
    u = [(1-w)/(1+w) for w in map(Fraction, weights)]
    if not 0 < observed < (1 << len(u)) or syndrome not in (0, 1) or any(not 0 <= a < 1 for a in u):
        raise ValueError("a nonempty observed set, Boolean syndrome and weights in (0,1] are required")
    a = prod(b for j,b in enumerate(u) if not observed >> j & 1)
    v = prod(b for j,b in enumerate(u) if observed >> j & 1)
    signed = -a if syndrome else a
    return (1-(v+signed)/(1+v*signed))/2


def relative_reply(rows, signing, weights, observed, pattern, nullity_cap=16):
    """Exact ratio to the independently tilted observed law from a small dual space."""
    if len(weights) != len(rows) or observed < 0 or observed >> len(rows) or pattern & ~observed:
        raise ValueError("weights and marked errors must refer to this row set")
    _, basis = fundamental(rows)
    if len(basis) > nullity_cap:
        raise ValueError("the requested dual space exceeds the enumeration budget")
    factors = [(1-w)/(1+w) for w in map(Fraction, weights)]
    if any(not 0 <= u < 1 for u in factors):
        raise ValueError("positive row weights of at most one are required")
    dual = [0]
    for b in basis:
        dual.extend([t ^ b for t in dual])
    numerator = denominator = Fraction(0)
    for t in dual:
        signed = 1-2*parity(t & signing)
        denominator += signed*prod(factors[j] for j in indices(t))
        numerator += signed*(1-2*parity(t & pattern))*prod(factors[j] for j in indices(t & ~observed))
    return numerator/denominator


def certify_orbit(rows, intended, draw, *, common=False, confidence_bits=8):
    """Test all basis syndromes of one fixed orbit from fresh included-row error bits."""
    if confidence_bits < 1:
        raise ValueError("confidence_bits must be positive")
    _, basis = fundamental(rows)
    rounds = confidence_bits + (max(1, len(basis))-1).bit_length()
    rounds += int(rounds % 2 == 0)
    cold = Fraction(1, 16*max(1, len(rows)))
    for cycle in basis:
        members = tuple(indices(cycle))
        marked = members[-1]
        weights = (cold,)*len(members) if common else (cold,)*(len(members)-1)+(Fraction(1),)
        votes = 0
        for _ in range(rounds):
            if common:
                flag = any(draw(members, marked, weights) for _ in range(3*len(members)))
            else:
                flag = draw(members, marked, weights)
            votes += int(flag)
        if int(2*votes > rounds) != parity(intended & cycle):
            return False
    return True
