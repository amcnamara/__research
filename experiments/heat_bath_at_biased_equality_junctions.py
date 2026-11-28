"""Exact single-source-variable heat bath for the padded five-row equality family."""

from fractions import Fraction
from functools import lru_cache

from check_sat_loss_at_five_row_junctions import clause_weight


COLD = Fraction(1, 1 << 256)


def expanded_source(n, edges, units):
    """Return proper source triples, using one-based sites and fresh source pads."""
    if units < 0:
        raise ValueError("unit multiplicity must be nonnegative")
    last = n
    clauses = []
    for x, y in edges:
        if x == y or not (1 <= x <= n and 1 <= y <= n):
            raise ValueError("expected distinct core endpoints")
        for u, v in ((x, y), (y, x)):
            last += 1
            clauses.extend(((-u, v, last), (-u, v, -last)))
    for x in range(1, n + 1):
        for _ in range(units):
            p, q = last + 1, last + 2
            last += 2
            clauses.extend((x, a, b) for a in (p, -p) for b in (q, -q))
    return clauses, last


@lru_cache(maxsize=None)
def coefficients(t=COLD, decorated=False):
    """Weight per cut edge and per false positive unit after all path sums."""
    h0, h1, h2, h3 = (clause_weight((1,) * k + (0,) * (3-k), t, decorated)
                      for k in range(4))
    return h0 * h3 / (h1 * h2), h0 * h1 / (h2 * h3)


def one_probabilities(degree, units, edge_weight, unit_weight):
    probabilities = []
    for ones in range(degree + 1):
        odds = edge_weight ** (degree - 2*ones) / unit_weight ** units
        probabilities.append(odds / (1 + odds))
    return probabilities


def bernoulli(probability, rng):
    """Compare a random binary fraction to an exact rational, one limb at a time."""
    numerator, denominator = probability.as_integer_ratio()
    while 0 < numerator < denominator:
        numerator = (numerator << 32) - rng.getrandbits(32) * denominator
    return numerator >= denominator


def first_source_pass(n, edges, units, rng, steps, decorated=False, initial=None):
    """Run the projected chain on its core-update clock and keep its first pass."""
    if n < 1 or units < 0 or steps < 0:
        raise ValueError("expected a nonempty core and nonnegative units and deadline")
    edges = tuple(edges)
    neighbors = [[] for _ in range(n)]
    for u, v in edges:
        if u == v or not (1 <= u <= n and 1 <= v <= n):
            raise ValueError("expected distinct core endpoints")
        neighbors[u-1].append(v-1)
        neighbors[v-1].append(u-1)
    degree = len(neighbors[0])
    if any(len(row) != degree for row in neighbors):
        raise ValueError("the benchmark uses regular graphs")
    bits = ([rng.getrandbits(1) for _ in range(n)] if initial is None
            else list(initial))
    if len(bits) != n or any(b not in (0, 1) for b in bits):
        raise ValueError("expected one Boolean bit per core site")
    source_size = 4 * (len(edges) + units*n)
    loss = sum(bits[u-1] != bits[v-1] for u, v in edges) + units * (n-sum(bits))
    probabilities = one_probabilities(degree, units, *coefficients(COLD, decorated))
    for elapsed in range(steps + 1):
        if 32*loss < 3*source_size:
            return elapsed, loss, tuple(bits)
        if elapsed == steps:
            break
        v = rng.randrange(n)
        count = sum(bits[u] for u in neighbors[v])
        updated = int(bernoulli(probabilities[count], rng))
        loss += (updated-bits[v]) * (degree-2*count-units)
        bits[v] = updated
    return None, loss, tuple(bits)
