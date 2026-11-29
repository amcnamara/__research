"""Literal parity shares, finite-field contraction and exact ensemble counts."""

from collections import defaultdict
from itertools import product


def parity_path_rows(syndromes):
    """The named order is y0, r1, y1, r2, y2, ... ."""
    rows = []
    for i, parity in enumerate(syndromes):
        names = (2 * i + 1, 2 * i + 2, 2 * i + 3)
        for bits in product(range(2), repeat=3):
            if sum(bits) % 2 != parity:
                rows.append(tuple(-name if bit else name for name, bit in zip(names, bits)))
    return tuple(rows)


def read_parity_path(rows):
    """Recover ordered (left, digit, right, parity) checks from the signed clauses."""
    forbidden = defaultdict(list)
    for row in rows:
        names = tuple(sorted(map(abs, row)))
        if len(names) != 3 or len(set(names)) != 3 or names[0] < 1:
            raise ValueError("expected three distinct positive names per scope")
        forbidden[names].append(tuple(sorted(-v for v in row if v < 0)))
    parity = {}
    incident = defaultdict(list)
    for names, corners in forbidden.items():
        parities = {len(corner) % 2 for corner in corners}
        if len(corners) != 4 or len(set(corners)) != 4 or len(parities) != 1:
            raise ValueError("the four clauses must forbid one parity")
        parity[names] = 1 - parities.pop()
        for name in names:
            incident[name].append(names)
    neighbors = {names: {} for names in forbidden}
    for name, scopes in incident.items():
        if len(scopes) == 2:
            a, b = scopes
            if b in neighbors[a]:
                raise ValueError("consecutive checks must intersect in one share")
            neighbors[a][b] = neighbors[b][a] = name
        elif len(scopes) > 2:
            raise ValueError("a path name can occur in at most two checks")
    ends = [scope for scope, adj in neighbors.items() if len(adj) < 2]
    if len(ends) != min(2, len(neighbors)) or not ends:
        raise ValueError("expected a nonempty path")
    current = min(ends)
    previous = None
    left = min(set(current) - set(neighbors[current].values()))
    ordered = []
    while current is not None:
        children = [item for item in neighbors[current] if item != previous]
        if len(children) > 1:
            raise ValueError("branch in a path")
        following = children[0] if children else None
        right = neighbors[current][following] if following else min(set(current) - {left})
        digit, = set(current) - {left, right}
        ordered.append((left, digit, right, parity[current]))
        previous, current, left = current, following, right
    if len(ordered) != len(neighbors):
        raise ValueError("disconnected path")
    return ordered


def path_score(prime, ordered, weights):
    """Contract weights indexed by their received variable names."""
    x, y = weights[ordered[0][0]]
    for _, digit, right, syndrome in ordered:
        a, b = weights[digit]
        if syndrome:
            a, b = b, a
        c, d = weights[right]
        x, y = c * (a*x + b*y) % prime, d * (b*x + a*y) % prime
    return (x + y) % prime


def ensemble_counts(prime, edges):
    """Count nonzero scores, compatible pin patterns (with multiplicity), and all vectors."""
    k = prime + 1
    eigenlines = 1 if prime == 2 else 2
    per_direction, axes = 1, 0
    both, singleton = k - 2, 2
    for _ in range(edges):
        per_direction, axes = (
            (k*k - 2*k + eigenlines) * per_direction + (k - 2) * axes,
            2 * (k - 1) * ((k - eigenlines) * per_direction + axes),
        )
        both, singleton = (
            k * (k - 2) * both + (k - 2)**2 * singleton,
            2 * k * both + (4*k - 6) * singleton,
        )
    return (k - 1) * per_direction + axes, both + singleton, k ** (2*edges + 1)
