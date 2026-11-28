"""Trace ribbon faces, check split-spin counts, and test pin stability on comparison edges."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from decoding_signed_nae_on_triangulated_surfaces import template
from isolated_words_from_private_linear_fibers import apply, basis, kernel, transpose


class Components:
    def __init__(self, n):
        self.parent = list(range(n))

    def root(self, i):
        while self.parent[i] != i:
            self.parent[i] = self.parent[self.parent[i]]
            i = self.parent[i]
        return i

    def join(self, i, j):
        self.parent[self.root(i)] = self.root(j)


def ribbon(edges, cycles):
    # Four flags per edge: two choices of endpoint and two choices of face side.
    n, m = max(max(e) for e in edges)+1, len(edges)
    edge_index = {e: i for i, e in enumerate(edges)}
    stars = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        stars[a].append(2*i)
        stars[b].append(2*i+1)
    side = [[] for _ in range(2*m)]
    links, faces = Components(2*m), Components(4*m)
    masks = []
    for face, cycle in enumerate(cycles):
        mask = 0
        for j, v in enumerate(cycle):
            pair = []
            for u in (cycle[j-1], cycle[(j+1) % len(cycle)]):
                e = edge_index[tuple(sorted((u, v)))]
                end = 2*e + (edges[e][1] == v)
                pair.append(end)
                mask |= 1 << e
            a, b = pair
            faces.join(2*a+len(side[a]), 2*b+len(side[b]))
            side[a].append(face)
            side[b].append(face)
            assert max(len(side[a]), len(side[b])) <= 2
            links.join(a, b)
        masks.append(mask)
    named_flags = {}
    for i, names in enumerate(side):
        for slot, name in enumerate(names):
            named_flags.setdefault(name, []).append(2*i+slot)
    split = []
    for ends in stars:
        groups = defaultdict(list)
        for end in ends:
            groups[links.root(end)].append(end)
        for group in groups.values():
            loose = [2*end+j for end in group for j in range(len(side[end]), 2)]
            assert len(loose) in (0, 2)
            if loose:
                faces.join(*loose)
            split.append(group)
    for i in range(m):
        a, b = 2*i, 2*i+1
        labels = side[a] + [None]*(2-len(side[a]))
        other = side[b] + [None]*(2-len(side[b]))
        if labels != other:
            assert labels == other[::-1]
            slots = (1, 0)
        else:
            slots = (0, 1)
        for s, t in enumerate(slots):
            faces.join(2*a+s, 2*b+t)
    for group in named_flags.values():
        assert len({faces.root(f) for f in group}) == 1
    assert len({faces.root(group[0]) for group in named_flags.values()}) == len(cycles)
    count_faces = len({faces.root(i) for i in range(4*m)})
    split_ends = {end: j for j, group in enumerate(split) for end in group}
    new_edges = [(split_ends[2*i], split_ends[2*i+1]) for i in range(m)]
    cut_rows = lambda es, v: [sum(1 << i for i, pair in enumerate(es) if vj in pair) for vj in range(v)]
    original = cut_rows(edges, n)
    divided = cut_rows(new_edges, len(split))
    old_rank, new_rank = len(basis(original)), len(basis(divided))
    k = new_rank-old_rank
    new_components = len(split)-new_rank
    genus = 2*new_components-len(split)+m-count_faces
    deficit = m-old_rank-len(basis(masks))
    assert len(basis(original+divided)) == new_rank
    assert 0 <= genus and 0 <= k and genus+k <= deficit
    return (deficit, k, genus), original, divided


def compressed_space(rows):
    words = [0]
    for row in basis(rows):
        words += [w ^ row for w in words]
    return words


def signed_count_control(rng, old, new, m):
    left, right = set(compressed_space(old)), set(compressed_space(new))
    checks = []
    for row in kernel(old, m):
        p = apply(new, row)
        if len(basis([*(apply(new, a) for a in checks), p])) > len(checks):
            checks.append(row)
    assert len(right) == len(left) << len(checks)
    assert {w for w in right if not apply(checks, w)} == left
    system = [(rng.randrange(4), rng.randrange(4)) for _ in range(m)]
    counts = Counter()
    faces = Counter()
    for w in right:
        loss = sum(pair[w >> i & 1] for i, pair in enumerate(system))
        syndrome = apply(checks, w)
        if w in left:
            counts[loss] += 1
        for twist in range(1 << len(checks)):
            faces[loss] += (-1)**((syndrome & twist).bit_count() & 1)
    assert all(v == counts[loss]*(1 << len(checks)) for loss, v in faces.items())
    return len(right)


def topology_controls(rng):
    small = [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 1), (1, 2, 3), (1, 3, 4)]
    edges = sorted({tuple(sorted(p)) for t in small for p in combinations(t, 2)})
    states = 0
    for s in range(1 << len(small)):
        cycles = [t for i, t in enumerate(small) if s >> i & 1]
        _, old, new = ribbon(edges, cycles)
        states += signed_count_control(rng, old, new, len(edges))
    # Named faces of K6 triangulate the projective plane.
    projective = [(0,1,2), (0,1,3), (0,2,4), (0,3,5), (0,4,5),
                  (1,2,5), (1,3,4), (1,4,5), (2,3,4), (2,3,5)]
    edges = list(combinations(range(6), 2))
    assert ribbon(edges, projective[:-1])[0] == (1, 0, 1)
    for side in (4, 5, 9):
        triangles = template(side)
        corners = [tuple(side if i == j else 0 for j in range(4)) for i in range(4)]
        names = sorted({u for t in triangles for u in t} - {corners[1]})
        index = {u: j for j, u in enumerate(names)}
        index[corners[1]] = index[corners[0]]
        cycles = [tuple(index[u] for u in t) for t in triangles]
        edges = sorted({tuple(sorted(p)) for t in cycles for p in combinations(t, 2)})
        assert len(edges) == 3*len(names)-3
        center = index[corners[0]]
        neighbors = {v for e in edges if center in e for v in e if v != center}
        link = Components(len(names))
        for a, b in edges:
            if a in neighbors and b in neighbors:
                link.join(a, b)
        assert len({link.root(v) for v in neighbors}) == 2
        assert ribbon(edges, cycles[:-1])[0] == (1, 1, 0)
    return states


def pin_controls(rng):
    seen = 0
    for _ in range(500):
        n = rng.randrange(4, 10)
        edges = [e for e in combinations(range(n), 2) if rng.randrange(3) == 0]
        if not edges:
            continue
        m = len(edges)
        old = [sum(1 << j for j, e in enumerate(edges) if v in e) for v in range(n)]
        degree = max(row.bit_count() for row in old)
        hidden_size = rng.randrange(2, 7)
        endpoints = [(rng.randrange(hidden_size), rng.randrange(hidden_size)) for _ in edges]
        drows = [sum(1 << i for i, (a, b) in enumerate(endpoints) if (a == v) ^ (b == v))
                 for v in range(hidden_size)]
        # Project the hidden join graph through arbitrary auxiliary coordinates.
        forget = rng.randrange(1 << m)
        visible = [i for i in range(m) if not forget >> i & 1]
        contracted = Components(hidden_size)
        for i, (a, b) in enumerate(endpoints):
            if forget >> i & 1:
                contracted.join(a, b)
        surviving = [(contracted.root(endpoints[i][0]), contracted.root(endpoints[i][1])) for i in visible]
        projected_rows = [sum(1 << i for i, (a,b) in enumerate(surviving) if (a == v) ^ (b == v))
                          for v in range(hidden_size)]
        coords = [1 << i for i in visible]
        old_cycles = kernel(drows, m)
        projected_basis = basis(apply(coords, v) for v in old_cycles)
        closed = kernel(projected_rows, len(visible))
        assert len(closed) == len(projected_basis) == len(basis(closed+projected_basis))
        # Pin enough native linear forms to make the proposed hidden boundary valid.
        defect = [apply(old, row) for row in drows]
        pins = basis(defect + [rng.randrange(1 << n) for _ in range(rng.randrange(3))])
        site_dirs = kernel(pins, n)
        edge_cols = transpose(old, m)
        image = basis(apply(edge_cols, x) for x in site_dirs)
        assert not any(apply(drows, w) for w in image)
        dim_old = len(basis(old))
        j = dim_old-len(image)
        h = m-len(basis(drows))-len(image)
        bad = sum(bool(w) for w in defect)
        assert bad <= 2*degree*j
        clean = [row for row, d in zip(drows, defect) if not d]
        assert m-dim_old-len(basis(clean)) <= h+(2*degree-1)*j
        # Check all actual frozen characters and collisions on this native pin space.
        values = [apply(site_dirs, col) for col in edge_cols]
        short = [v for v, col in zip(edge_cols, values) if col == 0]
        short += [edge_cols[a] ^ edge_cols[b] for a, b in combinations(range(m), 2)
                  if values[a] == values[b]]
        sparse_basis = basis(short)
        # Keep original independent short vectors, since reduced basis rows may be dense.
        selected = []
        for row in short:
            if len(basis([*selected, row])) > len(selected):
                selected.append(row)
        used = 0
        for row in selected:
            used |= row
        assert len(sparse_basis) <= len(pins) and used.bit_count() <= 4*len(pins)
        kept = [i for i, col in enumerate(edge_cols) if not col & used]
        assert all(values[i] != 0 and values.count(values[i]) == 1 for i in kept)
        assert m-len(kept) <= 4*degree*len(pins)
        seen += 1
    return seen


def main():
    rng = Random(27001)
    states = topology_controls(rng)
    pins = pin_controls(rng)
    print(f'64 cycle systems and {states} split cut words; all signed integer cost counts agree.')
    print('Checked K6 on the projective plane and three pinched triangulations through 324 faces.')
    print(f'{pins} arbitrary hidden incidence systems with affine pins, collisions and discarded rows.')


if __name__ == '__main__':
    main()
