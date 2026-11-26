"""Exhaustive small checks for tree tripods, their simultaneous parity loss, and triangle networks."""

from collections import Counter, defaultdict
from itertools import combinations, product


def rooted_code(tree, v, parent):
    return '(' + ''.join(sorted(rooted_code(tree, w, v) for w in tree[v] if w != parent)) + ')'


def tree_shapes(max_leaves):
    trees = [{0: [1, 2, 3], 1: [0], 2: [0], 3: [0]}]
    for n in range(3, max_leaves+1):
        yield n, trees
        new = {}
        for tree in trees:
            for u in tree:
                for v in tree[u]:
                    if v <= u:
                        continue
                    adj = {w: list(neighbors) for w, neighbors in tree.items()}
                    hub, leaf = len(adj), len(adj)+1
                    adj[u].remove(v)
                    adj[v].remove(u)
                    adj[u].append(hub)
                    adj[v].append(hub)
                    adj[hub], adj[leaf] = [u, v, leaf], [hub]
                    key = min(rooted_code(adj, s, -1) for s in adj)
                    new[key] = adj
        trees = list(new.values())


def path(tree, u, v, parent=-1):
    if u == v:
        return [u]
    for w in tree[u]:
        if w != parent:
            tail = path(tree, w, v, u)
            if tail:
                return [u] + tail
    return []


def packed_triples(tree, leaves):
    # Find an optimal packing directly by enumerating all three-leaf subtrees.
    options = []
    for a, b, c in combinations(leaves, 3):
        ab, bc, ca = (set(path(tree, i, j)) for i, j in [(a, b), (b, c), (c, a)])
        (median,) = ab & bc & ca
        mask = sum(1 << v for v in ab | bc | ca)
        options.append((mask, median, (a, b, c)))
    best = []

    def extend(start, used, selection):
        nonlocal best
        if len(selection) > len(best):
            best = list(selection)
        if len(best) == len(leaves)//3:
            return
        for i in range(start, len(options)):
            mask, median, ports = options[i]
            if not mask & used:
                extend(i+1, used | mask, selection + [(median, ports)])

    extend(0, 0, [])
    assert 4*len(best) >= len(leaves)-2
    return best


def test_simultaneous_loss(tree, leaves, tripods):
    # Group words by the theorem's entire conditioning, then inspect the full
    # label tuple at all packed medians, stronger than one excluded-pattern test.
    coords = {v: 1 << i for i, v in enumerate(leaves)}
    triple_masks = [sum(coords[v] for v in ports) for _, ports in tripods]
    outside = (1 << len(leaves)) - 1 - sum(triple_masks)
    branches = []
    for median, _ in tripods:
        sides = []
        for neighbor in tree[median]:
            sides.append(sum(coords[v] for v in leaves if path(tree, median, v)[1] == neighbor))
        branches.append(sides)
    fibers = defaultdict(Counter)
    for x in range(1 << len(leaves)):
        fixed = (x & outside, tuple((x & m).bit_count() % 2 for m in triple_masks))
        labels = tuple(tuple((x & s).bit_count() % 2 for s in sides) for sides in branches)
        for label in labels:
            assert sum(label) % 2 == x.bit_count() % 2
        fibers[fixed][labels] += 1
    for hist in fibers.values():
        assert len(hist) == 4**len(tripods) and set(hist.values()) == {1}
        for parity in (0, 1):
            candidates = [a for a in product(range(2), repeat=3) if sum(a) % 2 == parity]
            if next(iter(hist))[0] not in candidates:
                continue
            for forbidden in product(candidates, repeat=len(tripods)):
                assert sum(all(a != b for a, b in zip(labels, forbidden))
                           for labels in hist) == 3**len(tripods)
    return len(fibers)


def rank(rows):
    pivots = {}
    for w in rows:
        while w:
            i = w.bit_length() - 1
            if i not in pivots:
                pivots[i] = w
                break
            w ^= pivots[i]
    return len(pivots)


def test_triangles(tree, leaves):
    hubs = [v for v in tree if len(tree[v]) == 3]
    m = 3*len(hubs)
    edges = {}
    site_masks = []
    for i, h in enumerate(hubs):
        for j, v in enumerate(tree[h]):
            # This triangle port is the difference of two hidden coordinates.
            form = (1 << (3*i+j)) | (1 << (3*i+(j+1) % 3))
            edges[h, v] = form
            # Its hole depends on the two coordinates separately.
            site_masks.append(form)
    glue = [form ^ edges[v, h] for (h, v), form in edges.items() if v in hubs and v < h]
    assert rank(glue) == len(leaves)-3
    boundary = [edges[tree[v][0], v] for v in leaves]
    outputs = Counter()
    for active in product((0, 1, 2, 4), repeat=len(hubs)):
        hidden = sum(a << (3*i) for i, a in enumerate(active))
        if any((hidden & row).bit_count() % 2 for row in glue):
            continue
        x = sum(((hidden & row).bit_count() % 2) << j for j, row in enumerate(boundary))
        outputs[x] += 1
    assert set(outputs) == {x for x in range(1 << len(leaves)) if not x.bit_count() % 2}
    assert set(outputs.values()) == {1}
    # For each selected site set, the unrestricted normal span is coordinate
    # space on its touched hidden bits. Its restricted rank is dim(V+G)-dim G.
    touched = [0] * (1 << m)
    cache = {}
    delta = 0
    for s in range(1, 1 << m):
        bit = s & -s
        mask = touched[s ^ bit] | site_masks[bit.bit_length()-1]
        touched[s] = mask
        if mask not in cache:
            axes = [1 << j for j in range(m) if mask & (1 << j)]
            cache[mask] = rank(axes + glue) - len(glue)
        delta = max(delta, s.bit_count() - cache[mask])
    assert delta == len(leaves)-3
    return 1 << m


def main():
    shapes = subsets = fibers = triangle_shapes = 0
    worst = {}
    for n, trees in tree_shapes(10):
        min_p = n
        for tree in trees:
            leaves = sorted(v for v in tree if len(tree[v]) == 1)
            triples = packed_triples(tree, leaves)
            min_p = min(min_p, len(triples))
            fibers += test_simultaneous_loss(tree, leaves, triples)
            shapes += 1
            if n <= 7:
                subsets += test_triangles(tree, leaves)
                triangle_shapes += 1
        worst[n] = min_p
    print(f'{shapes} unlabelled trees, minimum optimal tripod packings by leaf count {worst}')
    print(f'{fibers} conditional fibers verified for all simultaneously forbidden triples')
    print(f'{triangle_shapes} triangle networks, {subsets} site subsets; exact deficiency n-3')


if __name__ == '__main__':
    main()
