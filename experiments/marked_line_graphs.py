"""Marked line-graph witness compression and exact subcubic three-pin checks."""

from collections import Counter, deque
from itertools import combinations
from random import Random

from quadratic_pair_dichotomy import bits, image, parity, rank


def dependency(values):
    pivots = {}
    for i, c in enumerate(values):
        v, word = c, 1 << i
        while v and v.bit_length() in pivots:
            row, support = pivots[v.bit_length()]
            v, word = v ^ row, word ^ support
        if not v:
            return word
        pivots[v.bit_length()] = v, word
    return 0


def independent_indices(values):
    # Delete dependencies without changing the total XOR of retained elements.
    indices = list(range(len(values)))
    while True:
        remove = dependency([values[i] for i in indices])
        if not remove:
            return indices
        indices = [j for i, j in enumerate(indices) if not (remove >> i & 1)]


def spanning_forest(edges, selected):
    incident = {}
    for i in bits(selected):
        u, v = edges[i]
        incident.setdefault(u, []).append((v, i))
        incident.setdefault(v, []).append((u, i))
    groups = []
    unseen = set(incident)
    while unseen:
        root = min(unseen)
        parent, order = {root: None}, [root]
        component, tree = 0, 0
        for u in order:
            for v, i in incident[u]:
                component |= 1 << i
                if v not in parent:
                    parent[v] = (u, i)
                    order.append(v)
                    tree |= 1 << i
        unseen -= set(order)
        groups.append((component, tree, order, parent))
    return groups


def tree_word(order, parent, boundary):
    parity_bits = boundary
    word = 0
    for v in reversed(order[1:]):
        if parity_bits >> v & 1:
            u, i = parent[v]
            word ^= 1 << i
            parity_bits ^= (1 << v) | (1 << u)
    assert not (parity_bits >> order[0] & 1)
    return word


def incidence(edges, selected):
    result = 0
    for i in bits(selected):
        u, v = edges[i]
        result ^= (1 << u) | (1 << v)
    return result


def legal(edges, signs, selected):
    boundary = incidence(edges, selected)
    return all(((boundary >> edges[i][0]) ^ (boundary >> edges[i][1]) ^ (signs >> i)) & 1 == 0
               for i in bits(selected))


def normalize(edges, labels, signs, original, k, stats):
    assert legal(edges, signs, original)
    components = spanning_forest(edges, original)
    keep = independent_indices([image(labels, c) for c, _, _, _ in components])
    cores = [components[j] for j in keep]
    m = len(cores)
    assert m <= k
    if not cores:
        assert image(labels, original) == 0
        return 0
    # Each chord supplies its fundamental cycle in the original spanning forest.
    boundary = incidence(edges, sum(c for c, _, _, _ in cores))
    chords, cycles = [], []
    kept_vertices, potentials, protected = [], {}, set()
    for comp, tree, order, parent in cores:
        root = order[0]
        protected.add(root)
        potentials[root] = 0
        for v in order[1:]:
            u, i = parent[v]
            potentials[v] = potentials[u] ^ labels[i]
        kept_vertices.append(set(order))
        for i in bits(comp ^ tree):
            u, v = edges[i]
            chords.append(i)
            cycles.append((1 << i) | tree_word(order, parent, (1 << u) | (1 << v)))
    chosen = independent_indices([image(labels, cycle) for cycle in cycles])
    assert len(chosen) <= k
    for i in chosen:
        protected.update(edges[chords[i]])
    while True:
        leaves = []
        for j, (_, _, order, parent) in enumerate(cores):
            vertices = kept_vertices[j]
            has_child = {parent[v][0] for v in order[1:] if v in vertices}
            leaves.extend((j, v) for v in sorted(vertices - protected - has_child))
        charges = [((1 << j) | (potentials[v] << m)) if boundary >> v & 1 else 0
                   for j, v in leaves]
        discard = dependency(charges)
        if not discard:
            break
        for i in bits(discard):
            j, v = leaves[i]
            kept_vertices[j].remove(v)
            stats['pruned_leaves'] += 1
    new = 0
    for j, (_, _, order, parent) in enumerate(cores):
        verts = kept_vertices[j]
        new |= tree_word([v for v in order if v in verts], parent,
                         boundary & sum(1 << v for v in verts))
    for i in chosen:
        new ^= cycles[i]
    assert not (new & ~original) and legal(edges, signs, new)
    assert image(labels, new) == image(labels, original)
    components = spanning_forest(edges, new)
    keep = independent_indices([image(labels, c) for c, _, _, _ in components])
    result = sum(components[j][0] for j in keep)
    assert legal(edges, signs, result) and image(labels, result) == image(labels, original)
    degree = Counter(v for i in bits(result) for v in edges[i])
    excess = sum(max(0, d-2) for d in degree.values())
    leaves = sum(d == 1 for d in degree.values())
    assert excess <= 7*k and leaves <= 9*k
    stats['chords'] += len(chosen)
    stats['strict_reductions'] += result != original
    return result


def path(rows, start, end, blocked=0, omit=None):
    if blocked & ((1 << start) | (1 << end)):
        return 0
    paths, queue = {start: 1 << start}, deque([start])
    while queue:
        v = queue.popleft()
        if v == end:
            return paths[v]
        for w in bits(rows[v] & ~blocked):
            if w in paths or (omit and {v,w} == set(omit)):
                continue
            paths[w] = paths[v] | (1 << w)
            queue.append(w)
    return 0


def subcubic(rows, pins):
    mask = sum(1 << i for i in pins)
    present = [(a, b) for a, b in combinations(pins, 2) if rows[a] >> b & 1]
    if len(present) in (0, 3):
        return mask
    if len(present) == 2:
        center = next(iter(set(present[0]) & set(present[1])))
        a, b = [w for w in pins if w != center]
        route = path(rows, a, b, (rows[center] & ~(1 << a | 1 << b)) | (1 << center))
        return route | (1 << center) if route else 0
    (u, v), = present
    w = next(i for i in pins if i not in (u, v))
    forbidden = rows[w] | (1 << w)
    avoid = path(rows, u, v, forbidden, (u,v))
    if avoid:
        return avoid | (1 << w)
    full = (1 << len(rows))-1
    u_side = sum(1 << j for j in range(len(rows)) if path(rows, u, j, forbidden, (u,v)))
    v_side = sum(1 << j for j in range(len(rows)) if path(rows, v, j, forbidden, (u,v)))
    for a in bits(rows[w]):
        for b in bits(rows[w] & ~(rows[a] | (1 << a))):
            left = path(rows, u, a, (full ^ (u_side | (1 << a))) | rows[b], (u,v))
            right = path(rows, v, b, (full ^ (v_side | (1 << b))) | rows[a], (u,v))
            if left and right:
                return left | right | (1 << w)
    return 0


def even(rows, x):
    return all(not parity(rows[i] & x) for i in bits(x))


def check_subcubic():
    checks = accepts = 0
    for n in range(3, 6):
        pairs = list(combinations(range(n), 2))
        for edges in range(1 << len(pairs)):
            rows = [0]*n
            for i in bits(edges):
                u, v = pairs[i]
                rows[u] |= 1 << v
                rows[v] |= 1 << u
            if max(x.bit_count() for x in rows) > 3:
                continue
            possible = [x for x in range(1 << n) if even(rows, x)]
            for pins in combinations(range(n), 3):
                mask = sum(1 << v for v in pins)
                witness = subcubic(rows, pins)
                assert bool(witness) == any(x & mask == mask for x in possible)
                if witness:
                    assert witness & mask == mask and even(rows, witness)
                    accepts += 1
                checks += 1
    return checks, accepts


def check_lines():
    stats = Counter()
    rng = Random(836115)
    for n in range(3, 9):
        for _ in range(4):
            edges = list(combinations(range(n), 2))
            rng.shuffle(edges)
            edges = edges[:min(9, len(edges))]
            labels = [rng.randrange(4) for _ in edges]
            line = [sum(1 << j for j, other in enumerate(edges) if i != j and set(uv) & set(other))
                    for i, uv in enumerate(edges)]
            signs = rng.getrandbits(len(edges))
            for w in range(1 << len(edges)):
                direct = all(parity(line[i] & w) == (signs >> i & 1) for i in bits(w))
                assert legal(edges, signs, w) == direct
                stats['edge_guard_checks'] += 1
                if direct:
                    normalize(edges, labels, signs, w, 2, stats)
                    stats['normalizations'] += 1
    # Dense large words and long branching trees make both compression stages active.
    for n in (18, 24, 31):
        for k in (1, 2, 3):
            for _ in range(12):
                parent = [(rng.randrange(v),v) for v in range(1,n)]
                extras = [(u,v) for u,v in combinations(range(n), 2) if (u,v) not in parent]
                edges = parent + rng.sample(extras, rng.randrange(n))
                selected = (1 << len(edges))-1
                boundary = incidence(edges, selected)
                signs = sum((((boundary >> u) ^ (boundary >> v)) & 1) << i
                            for i, (u,v) in enumerate(edges))
                labels = [rng.randrange(1 << k) for _ in edges]
                result = normalize(edges, labels, signs, selected, k, stats)
                new_boundary = incidence(edges, result)
                for i in bits(result):
                    u, v = edges[i]
                    original_pair = ((boundary >> u) & 1) | (((boundary >> v) & 1) << 1)
                    new_pair = ((new_boundary >> u) & 1) | (((new_boundary >> v) & 1) << 1)
                    assert original_pair == new_pair
                    table = rng.randrange(16) | (1 << original_pair)
                    assert table >> new_pair & 1
                    stats['ordered_table_checks'] += 1
                stats['large_words'] += 1
    assert stats['pruned_leaves'] and stats['chords']
    return dict(sorted(stats.items()))


if __name__ == '__main__':
    print('subcubic three-pin decisions, yes', check_subcubic())
    print('line graph', check_lines())
