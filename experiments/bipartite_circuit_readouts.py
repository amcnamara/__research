"""Exact small checks for the graph witness normalization, path charges, and BC-ROOT."""

from collections import deque
from itertools import combinations
from random import Random


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def sum_labels(labels, mask):
    result = 0
    for index in members(mask):
        result ^= labels[index]
    return result


def subset_sums(labels):
    values = [0]
    for label in labels:
        values += [value ^ label for value in values]
    return values


def rank(vectors):
    pivots = {}
    for value in vectors:
        while value and value.bit_length() in pivots:
            value ^= pivots[value.bit_length()]
        if value:
            pivots[value.bit_length()] = value
    return len(pivots)


def analyze_support(n, edges, mask, boundary=0):
    adjacency = [[] for _ in range(n)]
    for i in members(mask):
        a, b = edges[i]
        adjacency[a].append((b, i))
        adjacency[b].append((a, i))
    if sum((len(items) % 2) << i for i, items in enumerate(adjacency)) != boundary:
        return None
    support = {u for u in range(n) if adjacency[u]}
    unvisited = set(support)
    components = []
    while unvisited:
        initial = next(iter(unvisited))
        vertices = {initial}
        queue = deque([initial])
        while queue:
            for neighbor, _ in adjacency[queue.popleft()]:
                if neighbor not in vertices:
                    vertices.add(neighbor)
                    queue.append(neighbor)
        unvisited -= vertices
        components.append(vertices)
    h = mask.bit_count() - len(support) + len(components)
    templates = []
    seen_edges = set()
    for vertices in components:
        marks = {v for v in vertices if len(adjacency[v]) != 2} or {min(vertices)}
        paths = []
        for vertex in marks:
            for neighbor, edge in adjacency[vertex]:
                if edge in seen_edges:
                    continue
                seen_edges.add(edge)
                path_vertices = [vertex, neighbor]
                path_edges = [edge]
                while neighbor not in marks:
                    (neighbor, edge), = (
                        pair for pair in adjacency[neighbor] if pair[1] != edge
                    )
                    assert edge not in seen_edges
                    seen_edges.add(edge)
                    path_vertices.append(neighbor)
                    path_edges.append(edge)
                paths.append((path_vertices, path_edges))
        templates.append((marks, paths))
    assert len(seen_edges) == mask.bit_count()
    a = sum(len(marks) for marks, _ in templates)
    q = sum(len(paths) for _, paths in templates)
    assert q == h + a - len(components)
    if boundary:
        assert a <= 2 * h + 2 * boundary.bit_count()
        assert q <= 3 * h + 2 * boundary.bit_count()
    else:
        assert a <= h and q <= 2 * h
    return h, support, templates


def graph_test(n, edges, edge_labels, cut_labels, k):
    cycle_values = subset_sums(edge_labels)
    charges = [0] * n
    for (a, b), label in zip(edges, cut_labels):
        charges[a] ^= label
        charges[b] ^= label
    spins = []
    for s, value in enumerate(subset_sums(charges)):
        cut = sum(1 << i for i, (a, b) in enumerate(edges) if (s >> a ^ s >> b) & 1)
        assert value == sum_labels(cut_labels, cut)
        spins.append((cut, value))
    all_values = set()
    reduced_values = set()
    totals = [0, 0, 0]
    for mask, cycle_value in enumerate(cycle_values):
        data = analyze_support(n, edges, mask)
        if data is None:
            continue
        totals[0] += 1
        all_values.update(cycle_value ^ value for cut, value in spins if not cut & mask)
        h, support, templates = data
        if h > k:
            continue
        totals[1] += 1
        free = sorted(set(range(n)) - support)
        free_values = {
            sum_labels(charges, sum(1 << vertex for vertex in chosen))
            for count in range(min(len(free), k) + 1)
            for chosen in combinations(free, count)
        }
        mark_contributions = []
        reconstructed = 0
        ports = set()
        for marks, paths in templates:
            component_charge = sum_labels(charges, sum(1 << v for v in marks))
            for vertices, path_edges in paths:
                totals[2] += 1
                expanded = [vertices[0]]
                pathway_labels = []
                for a, b, i in zip(vertices, vertices[1:], path_edges):
                    p, q = n + 2 * i, n + 2 * i + 1
                    if edges[i] != (a, b):
                        p, q = q, p
                    expanded.extend((p, q, b))
                    pathway_labels.extend((0, edge_labels[i], 0))
                residual = expanded[1:-1]
                assert residual[0] != residual[-1] and not ports & {residual[0], residual[-1]}
                ports.update((residual[0], residual[-1]))
                assert len(set(residual)) == len(residual)
                assert all(v not in marks for v in residual)
                reconstructed ^= sum_labels(pathway_labels[1:-1], (1 << (len(residual) - 1)) - 1)
                interior_value = 0
                for bit in range(k):
                    vertex_bit = lambda v: (charges[v] >> bit) & 1 if v < n else 0
                    modulo = sum(vertex_bit(a) + vertex_bit(b)
                                 for a, b in zip(residual, residual[1:])) % 4
                    assert modulo in (0, 2)
                    interior_value |= (modulo // 2) << bit
                component_charge ^= interior_value
            mark_contributions.append(component_charge)
        assert reconstructed == cycle_value
        reduced_values.update(cycle_value ^ marked ^ extra
                              for marked in subset_sums(mark_contributions) for extra in free_values)
    assert reduced_values == all_values
    return totals


def closure_test(rng):
    r, n, k = rng.randint(1, 3), rng.randint(4, 7), rng.randint(1, 3)
    cols = [1 << i for i in range(r)] + [rng.randrange(1 << r) for _ in range(n - r)]
    ell = [rng.randrange(1 << k) for _ in cols]
    out = [rng.randrange(1 << k) for _ in cols]
    cycles = [(mask, label) for mask, (boundary, label) in
              enumerate(zip(subset_sums(cols), subset_sums(ell))) if not boundary]
    cocycles = []
    for spin in range(1 << r):
        cut = sum(1 << i for i, c in enumerate(cols) if (c & spin).bit_count() % 2)
        cocycles.append((cut, sum_labels(out, cut)))
    expected = {u for c, u in cycles for d, v in cocycles if v == 1 and not c & d}
    roots = [sum_labels(cols, sum(1 << i for i, o in enumerate(out) if (o >> j) & 1))
             for j in range(k)]
    lifted = [c | l << r for c, l in zip(cols, ell)]
    w = [1 << (r + j) for j in range(k)] + roots[1:]
    actual = set()
    for x in range(1 << n):
        picked = [lifted[i] for i in members(x)]
        if rank(picked + w + roots[:1]) == rank(picked + w):
            continue
        actual.update(u for u in range(1 << k) if rank(picked + [u << r]) == rank(picked))
    assert actual == expected
    return 1 << k


def hyper_test(n, edges, extra, k, rng):
    j = len(extra)
    cols = [(1 << a) ^ (1 << b) for a, b in edges] + extra
    ell = [rng.randrange(1 << k) for _ in cols]
    out = [rng.randrange(1 << k) for _ in cols]
    direct = set()
    cycles = [(c, value) for c, (boundary, value) in enumerate(
        zip(subset_sums(cols), subset_sums(ell))) if not boundary]
    for s in range(1 << n):
        d = sum(((s & col).bit_count() % 2) << i for i, col in enumerate(cols))
        dval = sum_labels(out, d)
        direct.update(value ^ dval for c, value in cycles if not c & d)
    charges = [sum_labels(out, sum(((col >> v) & 1) << i for i, col in enumerate(cols)))
               for v in range(n)]
    reduced = set()
    boundaries = 0
    for pattern, boundary in enumerate(subset_sums(extra)):
        active = list(members(pattern))
        augmented = [charge | sum(((extra[i] >> v) & 1) << (k + b)
                                  for b, i in enumerate(active)) for v, charge in enumerate(charges)]
        constant = sum_labels(ell[len(edges):], pattern)
        for c, ev in enumerate(subset_sums(ell[:len(edges)])):
            data = analyze_support(n, edges, c, boundary)
            if data is None:
                continue
            h, support, templates = data
            if h > k:
                continue
            boundaries += bool(boundary)
            component_values = []
            for marks, paths in templates:
                total = sum_labels(augmented, sum(1 << v for v in marks))
                for vertices, _ in paths:
                    total ^= sum_labels(augmented, sum(1 << v for v in vertices[1:-1]))
                component_values.append(total)
            free = sorted(set(range(n)) - support)
            for count in range(min(k + j, len(free)) + 1):
                for positive in combinations(free, count):
                    outside = sum_labels(augmented, sum(1 << v for v in positive))
                    for component_value in subset_sums(component_values):
                        readout = component_value ^ outside ^ ev ^ constant
                        if readout < 1 << k:
                            reduced.add(readout)
    assert direct == reduced
    return boundaries


def signed_test(rng):
    n, k = rng.randrange(3, 7), rng.randrange(1, 4)
    f = rng.randrange(n)
    zones = {v: rng.randrange(2) for v in range(n) if v != f}
    candidate = [(a, b) for a in range(n) for b in range(a, n)
                 if f in (a, b) or zones[a] == zones[b]]
    edges = [rng.choice(candidate) for _ in range(rng.randrange(1, 9))]
    ell = [rng.randrange(1 << k) for _ in edges]
    # Charge the balanced components and separator; choose an even total charge.
    charges = [0 if v != f and zones[v] else rng.randrange(1 << k) for v in range(n)]
    charges[f] ^= sum_labels(charges, (1 << n) - 1)
    # The algorithm works for arbitrary vertex readouts, whether or not a cut
    # representation realizes them on a disconnected graph.
    sigma = sum(rng.randrange(2) << e for e, (a, b) in enumerate(edges)
                if f in (a, b) or zones[a])
    switch = rng.randrange(1 << n)
    sign_original = sigma ^ sum(((switch >> a ^ switch >> b) & 1) << e
                                for e, (a, b) in enumerate(edges))
    target_boundary = 0
    edge_bits = []
    for e, (a, b) in enumerate(edges):
        edge_bits.append((1 << a) ^ (1 << b))
        if rng.randrange(2):
            target_boundary ^= edge_bits[e]
    result, normalized = set(), set()
    label_table = subset_sums(ell)
    charge_table = subset_sums(charges)
    for c, boundary in enumerate(subset_sums(edge_bits)):
        if boundary != target_boundary:
            continue
        h, support, templates = analyze_support(n, edges, c, boundary)
        for spin, spin_charge in enumerate(charge_table):
            cut = sum(((spin >> a ^ spin >> b) & 1) << e for e, (a, b) in enumerate(edges))
            if (cut ^ sign_original) & c:
                continue
            result.add(spin_charge ^ label_table[c])
        if h > k:
            continue
        segments = []
        all_marks = set()
        for marks, paths in templates:
            all_marks.update(marks)
            for vertices, ids in paths:
                cuts = [0] + [i for i in range(1, len(vertices) - 1) if vertices[i] == f] + [len(ids)]
                all_marks.update(vertices[i] for i in cuts)
                segments.extend((vertices[a:b + 1], ids[a:b]) for a, b in zip(cuts, cuts[1:]))
        for spin in range(1 << n):
            outside_positive = [v for v in range(n) if v not in support and spin >> v & 1]
            if len(outside_positive) > k:
                continue
            total = label_table[c] ^ charge_table[switch]
            total ^= sum_labels(charges, sum((spin >> v & 1) << v for v in all_marks))
            total ^= sum_labels(charges, sum(1 << v for v in outside_positive))
            for vertices, ids in segments:
                a, b = vertices[0], vertices[-1]
                left, right = spin >> a & 1, spin >> b & 1
                path_signs = [(sigma >> e) & 1 for e in ids]
                if (sum(path_signs) % 2) != left ^ right:
                    break
                interior = vertices[1:-1]
                if any(charges[v] for v in interior):
                    # All inner edges are balanced. An incident exception
                    # changes the port spin exactly on the appropriate end.
                    assert not any(path_signs[1:-1])
                    internal_spin = left ^ path_signs[0]
                    if internal_spin:
                        total ^= sum_labels(charges, sum(1 << v for v in interior))
            else:
                normalized.add(total)
    assert normalized == result


def main():
    rng = Random(471089)
    graphs = [
        (3, [(0, 0), (0, 0), (0, 1), (0, 1), (1, 2), (1, 2), (2, 2)]),
        (5, [(i, j) for j in range(5) for i in range(j)]),
        (6, [(i, (i + 1) % 6) for i in range(6)]),
    ]
    for _ in range(150):
        n = rng.randrange(2, 8)
        edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(1, 11))]
        graphs.append((n, edges))
    totals = [0, 0, 0]
    for n, edges in graphs:
        for k in (1, 2, 3):
            ell, out = ([rng.randrange(1 << k) for _ in edges] for _ in range(2))
            new = graph_test(n, edges, ell, out, k)
            totals = [a + b for a, b in zip(totals, new)]
    queries = sum(closure_test(rng) for _ in range(200))
    hypergraphs = [(4, [(a, b) for b in range(4) for a in range(b)], [15])]
    for _ in range(90):
        n = rng.randint(3, 7)
        edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randint(1, 7))]
        extra = [rng.randrange(1 << n) for _ in range(rng.randint(1, 3))]
        hypergraphs.append((n, edges, extra))
    boundary_count = sum(hyper_test(n, edges, extra, k, rng)
                         for n, edges, extra in hypergraphs for k in (1, 2, 3))
    for _ in range(200):
        signed_test(rng)
    print(f"{3 * len(graphs)} graph/readout instances; {totals[0]} even supports; "
          f"{totals[1]} bounded-rank supports; {totals[2]} checked labelled strands; "
          f"{queries} rooted-closure output pairs; {3 * len(hypergraphs)} hypergraph instances; "
          f"{boundary_count} tested bounded-rank nonempty-boundary supports; 200 signed instances")


if __name__ == "__main__":
    main()
