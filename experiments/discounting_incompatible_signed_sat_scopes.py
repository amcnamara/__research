"""Derandomize a strict incidence discount on signed ternaries of occurrence at most five."""

from collections import Counter, defaultdict
from itertools import combinations, product


def signed_tables(rows):
    weights = Counter()
    holes = defaultdict(set)
    incidence = defaultdict(set)
    degrees = Counter()
    for row in rows:
        scope = tuple(sorted(map(abs, row)))
        if len(scope) != 3 or not scope[0] or len(set(scope)) != 3:
            raise ValueError("expected three distinct positive site names up to literal sign")
        weights[scope] += 1
        degrees.update(scope)
        for v in scope:
            incidence[v].add(scope)
        negative = {-v for v in row if v < 0}
        holes[scope].add(sum(1 << j for j, v in enumerate(scope) if v in negative))
    if not weights or max(degrees.values()) > 5:
        raise ValueError("expected a nonempty source of occurrence at most five")
    return weights, holes, incidence


def paired_coordinates(holes, incidence):
    coordinates = {v: (v, 0) for v in incidence}
    protected = {s for s in holes if len(holes[s]) >= 3}
    covered = set()
    for s in protected:
        assert covered.isdisjoint(s)
        covered.update(s)
        allowed = set(range(8)) - holes[s]
        paired = len(holes[s]) == 3
        base = min(k for k in allowed if not paired or (k ^ 7) in allowed)
        for j, v in enumerate(s):
            coordinates[v] = s[0] if paired else None, (base >> j) & 1
    return coordinates, protected, covered


def walsh_cost(weights, holes, coordinates):
    """Coefficients of eight times occurrence loss in the independent free coin bits."""
    terms = Counter()
    for s, weight in weights.items():
        names = sorted({coordinates[v][0] for v in s} - {None})
        local = []
        for bits in product((0, 1), repeat=len(names)):
            flip = dict(zip(names, bits))
            point = sum((flip.get(coordinates[v][0], 0) ^ coordinates[v][1]) << j
                        for j, v in enumerate(s))
            if point in holes[s]:
                local.append(flip)
        for k in range(len(names)+1):
            for subset in combinations(names, k):
                total = sum((-1)**(sum(flip[v] for v in subset) % 2) for flip in local)
                terms[frozenset(subset)] += weight * (8 >> len(names)) * total
    return terms


def discounted_word(rows):
    weights, holes, incidence = signed_tables(rows)
    coordinates, protected, covered = paired_coordinates(holes, incidence)
    cost = walsh_cost(weights, holes, coordinates)
    neighbors = {s: set.union(*(incidence[v] for v in s)) - {s} for s in weights}
    exceptional = {s for s in weights if covered.intersection(s) or len(holes[s]) == 1}
    clean = {s for s in weights if s not in exceptional and neighbors[s].isdisjoint(exceptional)}
    blocked = set()
    pivots = {}
    saved = 0
    for s in sorted(clean, key=lambda s: (-weights[s], s)):
        if s in blocked:
            continue
        subsets = [frozenset(t) for k in (1, 2, 3) for t in combinations(s, k)]
        term = max(subsets, key=lambda t: abs(cost[t]))
        value = cost[term]
        assert abs(value) >= 2*weights[s]
        pivots[max(term)] = term, int(value > 0)
        saved += abs(value)
        blocked.add(s)
        for t in neighbors[s]:
            blocked.add(t)
            blocked.update(neighbors[t])

    # On each retained parity, eliminate its last bit as the parity of its other bits and the pin.
    restricted = Counter()
    for scope, coeff in cost.items():
        new_scope = scope
        for v in scope:
            if v in pivots:
                support, parity = pivots[v]
                new_scope = new_scope ^ support
                coeff *= 1-2*parity
        restricted[new_scope] += coeff
    empty = frozenset()
    assert restricted[empty] == cost[empty]-saved
    assert 57*restricted[empty] <= 8*14*sum(weights.values())

    # At a free coin, only terms whose other bits are already fixed affect its conditional mean.
    closing = defaultdict(list)
    for scope, coeff in restricted.items():
        if scope and coeff:
            v = max(scope)
            closing[v].append((scope-{v}, coeff))
    bits = {}
    coins = {c for c, _ in coordinates.values() if c is not None}
    for v in sorted(coins-pivots.keys()):
        slope = sum(coeff * (-1)**(sum(bits[w] for w in others) % 2) for others, coeff in closing[v])
        bits[v] = int(slope > 0)
    for v, (support, parity) in pivots.items():
        bits[v] = (parity+sum(bits[w] for w in support-{v})) % 2
    word = {v: bits.get(c, 0) ^ sign for v, (c, sign) in coordinates.items()}
    paid = sum(weight for s, weight in weights.items()
               if sum(word[v]<<j for j, v in enumerate(s)) in holes[s])
    assert 8*paid <= restricted[empty]
    return word, (len(protected), len(clean), len(pivots), cost[empty], saved, paid)
