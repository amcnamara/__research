"""Read the index classes of complete folded stars and undo their independent Boolean gauges."""

from collections import Counter, defaultdict
from dataclasses import dataclass


def components(graph):
    seen = set()
    for v in graph:
        if v in seen:
            continue
        group = {v}
        stack = [v]
        seen.add(v)
        while stack:
            u = stack.pop()
            for w in graph[u]:
                if w not in seen:
                    seen.add(w)
                    group.add(w)
                    stack.append(w)
        yield group


def projected_signature(star, signed_name):
    def literal(v):
        return signed_name[abs(v)] if v > 0 else -signed_name[abs(v)]
    return tuple(sorted(tuple(sorted(tuple(sorted((literal(x), literal(y)))) for x, y in arm))
                        for arm in star))


@dataclass
class IndexQuotient:
    signed_name: dict
    index: dict
    weights: Counter


def remove_indices(weights, *, omit_connectors=True, match_names=None):
    """Input is the multiset of pairs of signed banks from the preceding Pauli quotient."""
    edges = defaultdict(Counter)
    for star, weight in weights.items():
        for bank in star:
            for a, b in bank:
                x, y = abs(a), abs(b)
                edges[x][y] += weight * (1 if (a < 0) == (b < 0) else -1)
                edges[y][x] = edges[x][y]
    private = {x for x, links in edges.items() if len(links) <= 4} if omit_connectors else set()
    core = Counter()
    together = defaultdict(set)
    for star, weight in weights.items():
        sites = {abs(v) for bank in star for pair in bank for v in pair}
        if sites & private:
            continue
        for x in sites:
            together[x].update(sites-{x})
        core[star] = weight
    edges = {x: {y: k for y, k in edges[x].items() if y in together} for x in together}
    signed_name = {}
    local_index = {}
    scopes = []
    for sites in components(edges):
        blocks = sorted({frozenset(sites-together[x]) for x in sites}, key=min)
        if len(blocks) < 3 or sum(map(len, blocks)) != len(sites):
            raise ValueError("missing cooccurrences do not define at least three index classes")
        if len(set.union(*(set(b) for b in blocks))) != len(sites):
            raise ValueError("the local index classes overlap")
        scope = len(scopes)
        for j, block in enumerate(blocks):
            for v in block:
                local_index[v] = (scope, j)
        first = blocks[0]
        scopes.append(blocks)
        if match_names is not None:
            continue
        for j, block in enumerate(blocks):
            witness = blocks[1 if j != 1 else 2]
            lookup = {frozenset(edges[u].keys() & witness): u for u in first}
            if len(lookup) != len(first):
                raise ValueError("the right support has repeated open neighborhoods")
            for v in block:
                partners = frozenset(edges[v].keys() & witness)
                u = lookup.get(partners)
                if u is None:
                    raise ValueError("neighbors disagree on the third index")
                signs = set()
                for w in partners:
                    l, r = edges[v][w], edges[u][w]
                    if abs(l) != abs(r):
                        raise ValueError("indexed magnitudes disagree")
                    if l:
                        signs.add((l < 0) != (r < 0))
                if len(signs) != 1:
                    raise ValueError("indexed gauges lack a common signed neighbor")
                signed_name[v] = -u if signs.pop() else u

    observed = defaultdict(lambda: defaultdict(set))
    for x, others in together.items():
        i, a = local_index[x]
        for y in others:
            j, b = local_index[y]
            if i != j:
                observed[i, j][a].add(b)
    matched = defaultdict(dict)
    for (i, j), groups in observed.items():
        size = len(scopes[j])
        perm = []
        for a in range(len(scopes[i])):
            missing = set(range(size))-groups[a]
            if len(missing) != 1:
                raise ValueError("scope contacts do not determine a common index")
            perm.append(missing.pop())
        if sorted(perm) != list(range(size)):
            raise ValueError("two local index classes collapse across a contact")
        matched[i][j] = perm
    index = {}
    for root in range(len(scopes)):
        if root in index:
            continue
        index[root] = list(range(len(scopes[root])))
        stack = [root]
        while stack:
            i = stack.pop()
            for j, perm in matched[i].items():
                image = [None]*len(perm)
                for a, b in enumerate(perm):
                    image[b] = index[i][a]
                if j not in index:
                    index[j] = image
                    stack.append(j)
                elif index[j] != image:
                    raise ValueError("inconsistent index permutation around a scope cycle")
    aligned = {v: index[i][j] for v, (i, j) in local_index.items()}
    if match_names is not None:
        signed_name = match_names(core, scopes, aligned)
    result = Counter()
    for star, weight in core.items():
        result[projected_signature(star, signed_name)] += weight
    return IndexQuotient(signed_name, aligned, result)
