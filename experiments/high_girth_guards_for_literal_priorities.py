"""Finite certification and enumeration of the fixed-girth guards used in the reduction."""

from itertools import combinations, permutations

import networkx as nx


def signed_lift(layers, positive):
    """Each pair of permutations supplies the second and third ports of a clause layer."""
    if not layers or not 0 < positive < len(layers):
        raise ValueError("expected positive successor and negative layers")
    n = len(layers[0][0])
    names = set(range(n))
    rows = []
    for ell, (left, right) in enumerate(layers):
        if len(left) != n or len(right) != n or set(left) != names or set(right) != names:
            raise ValueError("each port must be a permutation of the variable sheets")
        for i in range(n):
            a, b = left[i] + 1, right[i] + 1
            rows.append((-(i + 1), a, b) if ell < positive else (-(i + 1), -a, -b))
    return tuple(rows)


def guard_certificate(rows, n, positive, girth, prefix_size, hits_per_name):
    """Decide the finite predicates in the fixed-parameter existence proof exactly."""
    if n < 1 or not 0 < prefix_size <= n or len(rows) % n or len(rows) <= (positive + 1) * n:
        raise ValueError("inconsistent layer or prefix sizes")
    graph = nx.Graph()
    names = set(range(n))
    owner_rows = [[] for _ in range(n)]
    all_negative = []
    for j, row in enumerate(rows):
        sites = tuple(abs(v) - 1 for v in row)
        if len(set(sites)) != 3 or not set(sites) <= names:
            return False
        head, a, b = sites
        if head != j % n:
            raise ValueError("the first port must be in the normalized layer order")
        bits = (1 << a) | (1 << b)
        if j < positive * n:
            if not (row[0] < 0 < min(row[1:])):
                raise ValueError("expected the two positive successor literals")
            owner_rows[head].append(bits)
        else:
            if max(row) >= 0:
                raise ValueError("expected a negative layer")
            if j < len(rows) - n:
                all_negative.append(bits | (1 << head))
        graph.add_edges_from((v, n + j) for v in sites)
    if not nx.is_connected(graph) or nx.girth(graph) <= girth:
        return False
    for subset in combinations(range(n), prefix_size):
        mask = sum(1 << i for i in subset)
        supported = sum(bool(mask & pair) for i in subset for pair in owner_rows[i])
        if supported >= prefix_size * hits_per_name:
            return False
    seen = set()
    stack = [1 << i for i in range(n)]
    while stack:
        mask = stack.pop()
        if mask in seen:
            continue
        seen.add(mask)
        if any(mask & triple == triple for triple in all_negative):
            continue
        missing = next((peer for i, rules in enumerate(owner_rows) if mask >> i & 1
                        for peer in rules if not mask & peer), None)
        if missing is None:
            return False
        low = missing & -missing
        stack.extend((mask | low, mask | (missing ^ low)))
    return True


def enumerate_layers(n, count):
    """Lazy depth-first enumeration with no factorial-size permutation pool."""
    prefix = []
    def generate():
        if len(prefix) == count:
            yield tuple(prefix)
        else:
            for left in permutations(range(n)):
                for right in permutations(range(n)):
                    prefix.append((left, right))
                    yield from generate()
                    prefix.pop()
    yield from generate()


def fixed_girth_guard(girth):
    """Finite exhaustive precomputation for each fixed girth, with no claimed practical bound."""
    n = 600
    while True:
        for layers in enumerate_layers(n, 56):
            rows = signed_lift(layers, 8)
            if guard_certificate(rows, n, 8, max(4, girth), n // 24, 4):
                return rows
        n += 1
