"""Forest-cluster restrictions and sparse affine rows in the literal native coordinates."""

from collections import Counter, deque
from itertools import combinations

from composed_degree_of_shared_boolean_gates import add
from hard_restrictions_on_native_conjunction_chains import source_signals


def native_atoms(rows, mode, anchor):
    signals, centers = source_signals(rows, mode, anchor, 2)
    atoms = {}
    names = []
    for signal, center in zip(signals, centers):
        offset = signal.get(0, 0)
        if center is not None:
            normalized = {m: v for m, v in signal.items() if m}
            assert atoms.setdefault(center, normalized) == normalized
        names.append((0 if center is None else 1 << center, offset))
    return signals, atoms, names


def included_indices(word):
    while word:
        bit = word & -word
        yield bit.bit_length()-1
        word ^= bit


def native_parity(mask, offset, atoms):
    result = {0: 1} if offset else {}
    for i in included_indices(mask):
        result = add(result, atoms[i], 2)
    return result


def short_path(adjacency, sources, targets, limit):
    previous = {s: None for s in sources}
    queue = deque((s, 0) for s in sources)
    while queue:
        v, depth = queue.popleft()
        if v in targets:
            path = []
            while v is not None:
                path.append(v)
                v = previous[v]
            return path
        if depth < limit:
            for u in adjacency[v]:
                if u not in previous:
                    previous[u] = v
                    queue.append((u, depth+1))
    return None


def close_native_centers(q, adjacency, centers):
    clusters = [{c} if c < q else {c, *adjacency[c]} for c in centers]
    merges = 0
    while True:
        for i, j in combinations(range(len(clusters)), 2):
            path = short_path(adjacency, {v for v in clusters[i] if v < q},
                              {v for v in clusters[j] if v < q}, 8)
            if path is not None:
                joined = clusters[i] | clusters[j] | set(path)
                for c in path:
                    if c >= q:
                        joined.update(adjacency[c])
                clusters[i] = joined
                del clusters[j]
                merges += 1
                break
        else:
            return clusters, merges


def local_models(rows, q, cluster):
    sites = sorted(v for v in cluster if v < q)
    constraints = [rows[v-q] for v in cluster if v >= q]
    for mask in range(1 << len(sites)):
        pins = {v: mask >> i & 1 for i, v in enumerate(sites)}
        if all(any(pins[abs(l)-1] == int(l > 0) for l in row) for row in constraints):
            yield pins


def independent_indices(words):
    basis = {}
    selected = []
    for i, word in enumerate(words):
        while word:
            pivot = word.bit_length()-1
            if pivot not in basis:
                basis[pivot] = word
                selected.append(i)
                break
            word ^= basis[pivot]
    return selected


def heavy_threshold(basis, levels):
    counts = Counter(v for row in basis for v in included_indices(row))
    threshold = min((1 << i for i in range(levels)),
                    key=lambda d: d*sum(m > d for m in counts.values()))
    heavy = sum(1 << v for v, count in counts.items() if count > threshold)
    return threshold, heavy


def pack_light_rows(basis, heavy, near):
    light = [row & ~heavy for row in basis]
    independent = independent_indices(light)
    chosen = []
    occupied = 0
    for i in independent:
        if not light[i] & occupied:
            chosen.append(i)
            for v in included_indices(light[i]):
                occupied |= near[v]
    return independent, chosen
