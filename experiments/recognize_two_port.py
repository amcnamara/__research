"""Recover and solve type-constant induced-even graph instances from raw rows."""

from itertools import combinations
from random import Random

from prime_moment_obstruction import BASE, LABELS, MATCH, host, image, violation
from prime_cancellation import graph_rows


def cells_from_labels(groups, labels):
    refined = []
    for cell in groups:
        pieces = {}
        for v in cell:
            pieces.setdefault(labels[v], []).append(v)
        refined.extend(map(tuple, pieces.values()))
    return tuple(refined)


def certify(rows, labels, cells):
    """Return cross-rectangles and paired cells, or None on an invalid partition."""
    n = len(rows)
    if sorted(v for cell in cells for v in cell) != list(range(n)):
        return None
    masks = [sum(1 << v for v in cell) for cell in cells]
    if any(not cell or any(labels[v] != labels[cell[0]] for v in cell) for cell in cells):
        return None
    mates = [None] * len(cells)
    joins = [0] * len(cells)
    for i, j in combinations(range(len(cells)), 2):
        values = [rows[v] & masks[j] for v in cells[i]]
        if all(a == 0 for a in values):
            continue
        if all(a == masks[j] for a in values):
            joins[i] |= 1 << j
            joins[j] |= 1 << i
            continue
        if mates[i] is not None or mates[j] is not None:
            return None
        mates[i], mates[j] = j, i
    return joins, mates


def recover(rows, labels):
    n = len(rows)
    # Process a full equal-distance batch before interpreting its partition.
    buckets = {}
    for i, j in combinations(range(n), 2):
        distance = (rows[i] ^ rows[j]).bit_count()
        buckets.setdefault(distance, []).append((i, j))
    parent = list(range(n))

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    best = tuple((i,) for i in range(n))
    for distance in sorted(buckets):
        changed = False
        for i, j in buckets[distance]:
            u, v = find(i), find(j)
            if u != v:
                parent[u] = v
                changed = True
        if not changed:
            continue
        groups = {}
        for v in range(n):
            groups.setdefault(find(v), []).append(v)
        cells = cells_from_labels(groups.values(), labels)
        if len(cells) < len(best) and certify(rows, labels, cells) is not None:
            best = cells
    return best


def witness(rows, labels, target, cells):
    joins, mates = certify(rows, labels, cells)
    cell_labels = [labels[cell[0]] for cell in cells]
    for spin in range(1 << len(cells)):
        if image(cell_labels, spin) != target:
            continue
        marks = image(joins, spin)
        word = 0
        for i, cell in enumerate(cells):
            if not (spin >> i & 1):
                continue
            j = mates[i]
            mark = marks >> i & 1
            if j is None or not (spin >> j & 1):
                if mark:
                    break
                word |= 1 << cell[0]
            elif i < j:
                if mark != (marks >> j & 1):
                    break
                u, v = next((u, v) for u in cell for v in cells[j] if (rows[u] >> v & 1) == mark)
                word |= (1 << u) | (1 << v)
        else:
            assert not violation(rows, word) and image(labels, word) == target
            return word
    return None


def from_anchors(rows, labels, anchors, owner):
    cells = [[] for _ in anchors]
    for v in range(len(rows)):
        candidates = [i for i, a in enumerate(anchors) if labels[a] == labels[v] and
                      all(((rows[v] ^ rows[a]) >> b & 1) == 0
                          for j, b in enumerate(anchors) if owner[j] != owner[i])]
        if len(candidates) != 1:
            return None
        cells[candidates[0]].append(v)
    if any(a not in cell for a, cell in zip(anchors, cells)):
        return None
    if certify(rows, labels, cells) is not None:
        return tuple(map(tuple, cells))
    return None


def replay_host(m, rng):
    edges = [(i, (i+1) % m) for i in range(m)] + [(i, i+m//2) for i in range(m//2)]
    incidence = graph_rows(m+len(edges), [(i, m+e) for e, ends in enumerate(edges) for i in ends])
    n = len(incidence)
    full = (1 << n) - 1
    block = [full ^ (1 << i) ^ row for i, row in enumerate(incidence)]
    rows, _ = host(BASE, MATCH, [block]*6, [(full >> m) << m]*6)
    order = list(range(len(rows)))
    rng.shuffle(order)
    new = [sum(((rows[v] >> u) & 1) << k for k, u in enumerate(order)) for v in order]
    labels = [LABELS[v//n] for v in order]
    anchors = [order.index(i*n+j) for i in range(6) for j in (0, m)]
    known = from_anchors(new, [0]*len(new), anchors, [i//2 for i in range(12)])
    assert known and len(known) == 12
    cells = recover(new, labels)
    assert len(cells) <= 12 and witness(new, labels, 1, cells) is None
    return len(new), len(cells)


if __name__ == '__main__':
    rng = Random(6742)
    count = 0
    for n in range(1, 10):
        for _ in range(15):
            rows = graph_rows(n, [e for e in combinations(range(n), 2) if rng.randrange(2)])
            labels = [rng.randrange(8) for _ in rows]
            cells = recover(rows, labels)
            available = {image(labels, w) for w in range(1 << n) if not violation(rows, w)}
            for target in range(8):
                assert (witness(rows, labels, target, cells) is not None) == (target in available)
                count += 1
    print(count, 'raw graph decisions;', [replay_host(m, rng) for m in (10, 12, 16, 22)],
          'permuted prime-family orders and recovered cell counts')
