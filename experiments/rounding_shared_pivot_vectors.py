"""Round one supplied rational unit vector per exterior name and score the signed clauses."""

from fractions import Fraction as F
from functools import lru_cache
from math import comb

from mixed_nae_rounding_at_the_original_clause_cutoff import GaussianQuantiles, conditional_mixed_word
from signed_population_classes_on_robust_row_inputs import loss


def signed_groups(clauses, pivots, vectors=None):
    groups = {}
    dimension = None
    checked = set()
    for row in clauses:
        if len(row) != 3 or any(type(v) is not int or v == 0 for v in row) or len(set(map(abs, row))) != 3:
            raise ValueError("expected proper signed ternary clauses")
        selected = [v for v in row if abs(v) in pivots]
        if len(selected) != 1:
            raise ValueError("each row needs exactly one designated pivot")
        pivot, = selected
        edge = tuple(v for v in row if v != pivot)
        for lit in edge:
            name = abs(lit)
            if vectors is not None and name not in checked:
                if name not in vectors:
                    raise ValueError("a named exterior vector is missing")
                axis = vectors[name]
                if dimension is None:
                    dimension = len(axis)
                if (len(axis) != dimension or any(not isinstance(a, (int, F)) for a in axis)
                        or sum(a*a for a in axis) != 1):
                    raise ValueError("expected rational unit vectors of common dimension")
                checked.add(name)
        groups.setdefault(abs(pivot), ([], []))[pivot < 0].append(edge)
    return groups


def active_edges(groups, vectors):
    """Select the cheaper group at each star, using the supplied signed Gram."""
    chosen = []
    total = F(0)
    for sides in groups.values():
        prices = []
        for side in sides:
            value = F(0)
            for i, j in side:
                inner = sum(a*b for a, b in zip(vectors[abs(i)], vectors[abs(j)]))
                value += F(1 + (inner if (i < 0) == (j < 0) else -inner), 2)
            prices.append(value)
        use = int(prices[1] < prices[0])
        chosen.extend(sides[use])
        total += prices[use]
    return chosen, total


def finish(groups, exterior):
    word = dict(exterior)
    failures = 0
    for pivot, sides in groups.items():
        critical = [sum(not any(word[abs(v)] ^ (v < 0) for v in edge) for edge in side)
                    for side in sides]
        word[pivot] = int(critical[1] < critical[0])
        failures += min(critical)
    return word, failures


@lru_cache(maxsize=32768)
def expected_group_minimum(known_a, open_a, known_b, open_b):
    total = sum(min(known_a+i, known_b+j)*comb(open_a, i)*comb(open_b, j)
                for i in range(open_a+1) for j in range(open_b+1))
    return F(total, 2**(open_a+open_b))


def fair_opposition_word(clauses, pivots):
    """Construct a scalar word attaining the fair-binomial bound on the group minimum."""
    groups = signed_groups(clauses, set(pivots))
    touching = {}
    for pivot, sides in groups.items():
        for side in sides:
            for edge in side:
                for literal in edge:
                    affected = touching.setdefault(abs(literal), set())
                    if pivot in affected:
                        raise ValueError("each star needs distinct exterior positions")
                    affected.add(pivot)
    bits = {}

    def price(pivot):
        parameters = []
        for side in groups[pivot]:
            known = unknown = 0
            for a, b in side:
                if abs(a) in bits and abs(b) in bits:
                    known += (bits[abs(a)] ^ (a < 0)) == (bits[abs(b)] ^ (b < 0))
                else:
                    unknown += 1
            parameters.extend((known, unknown))
        return expected_group_minimum(*parameters)

    bound = sum(price(pivot) for pivot in groups)
    for name, affected in touching.items():
        two = []
        for bit in (0, 1):
            bits[name] = bit
            two.append(sum(price(pivot) for pivot in affected))
        bits[name] = int(two[1] < two[0])
    cost = sum(price(pivot) for pivot in groups)
    assert cost <= bound
    word, _ = finish(groups, bits)
    return word, int(cost), bound


def round_pivot_vectors(clauses, pivots, vectors):
    """Return a named word and its actual loss. In the plane minimize over all open chambers."""
    clauses = tuple(clauses)
    groups = signed_groups(clauses, set(pivots), vectors)
    if not groups:
        return {}, 0
    names = sorted({abs(lit) for sides in groups.values() for side in sides for edge in side for lit in edge})
    axes = {name: vectors[name] for name in names}
    dimension = len(axes[names[0]])
    best = None

    def consider(bits):
        nonlocal best
        for flip in (0, 1):
            word, failed = finish(groups, {name: b ^ flip for name, b in bits.items()})
            if best is None or failed < best[1]:
                best = word, failed

    # This odd sign rule respects all exact signed antipodes, in every dimension.
    consider({v: int(next(a for a in axis if a) < 0) for v, axis in axes.items()})
    if dimension != 2:
        for j in range(dimension):
            consider({v: int(a[j] < 0) for v, a in axes.items()})
    if dimension == 2 and best[1] > 0:
        for x, y in set(map(tuple, axes.values())):
            # Evaluate just after the normal (-y,x), rotating counterclockwise.
            # The sign of the tangent resolves every collinear tie simultaneously.
            bits = {}
            for name, (a, b) in axes.items():
                projection = x*b - y*a
                tangent = -x*a - y*b
                bits[name] = int(projection < 0 or (projection == 0 and tangent < 0))
            consider(bits)
    elif dimension > 2 and 32*best[1] >= 3*len(clauses):
        edges, _ = active_edges(groups, axes)
        scale = 8192 * (dimension + 1)
        rounded = {v: tuple(round(scale*a) for a in axis) for v, axis in axes.items()}
        grid = GaussianQuantiles(131072 * (dimension + 1))
        bits = conditional_mixed_word(rounded, edges, (grid.quantile(i) for i in range(grid.mesh)))
        consider(bits)
    word, failed = best
    assert loss(clauses, word) == failed
    return word, failed
