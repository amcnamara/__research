"""Finite controls for extracting three-root forest states from matching components."""

from itertools import combinations, product
from functools import reduce
from operator import xor

from grouped_tree_selection import rank


def bipyramid(half):
    n = 2 * half
    top, bottom = n, n + 1
    black = [(top if i % 2 == 0 else bottom, i, (i + 1) % n) for i in range(n)]
    return black[0], black[1:]


def states(roots, faces):
    def extend(prefix, used):
        if len(prefix) == len(faces):
            yield prefix
            return
        for v in faces[len(prefix)]:
            if v not in used:
                yield from extend(prefix + (v,), used | {v})
    return list(extend((), set(roots)))


def quotient(roots, faces, support):
    vertices = set(roots).union(*faces)
    parent = list(range(max(vertices) + 1))

    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def join(a, b):
        a, b = find(a), find(b)
        parent[a] = b
        return a != b

    join(roots[0], roots[1])
    join(roots[1], roots[2])
    for f, options in zip(faces, support):
        if len(options) == 1:
            v, = options
            if not join(*(w for w in f if w != v)):
                return None
    representatives = {find(v) for v in vertices} - {find(roots[0])}
    numbers = {v: 1 << j for j, v in enumerate(sorted(representatives))}
    return {v: numbers.get(find(v), 0) for v in vertices}


def elementary_blocks(support):
    left = {i for i, allowed in enumerate(support) if len(allowed) > 1}
    blocks = []
    while left:
        block = set()
        sites = set(support[next(iter(left))])
        while True:
            adjacent = {i for i in left if sites.intersection(support[i])}
            if not adjacent:
                break
            block.update(adjacent)
            left.difference_update(adjacent)
            sites.update(*(support[i] for i in adjacent))
        blocks.append(tuple(sorted(block)))
    return blocks


def columns(faces, indices, s, tags):
    return [reduce(xor, (tags[u] for u in faces[t] if u != v), 0)
            for t, v in zip(indices, s)]


def matrix_rows(cols, rows):
    return [sum(((v >> j) & 1) << i for i, v in enumerate(cols)) for j in range(rows)]


def pinned_test(roots, faces, matches):
    support = [set(col) for col in zip(*matches)]
    tags = quotient(roots, faces, support)
    if tags is None:
        return 'forced-cycle', 0
    blocks = elementary_blocks(support)
    indices = sorted(i for block in blocks for i in block)
    r = len(indices)
    base = matches[0]
    a0 = columns(faces, indices, [base[t] for t in indices], tags)
    options, dirs = [], []
    for block in blocks:
        choices = sorted({tuple(s[t] for t in block) for s in matches})
        baseline = columns(faces, block, [base[t] for t in block], tags)
        direction = set()
        rows = []
        for choice in choices:
            delta = [u ^ v for u, v in zip(columns(faces, block, choice, tags), baseline)]
            direction.update(w for w in delta if w)
            row = sum(1 << indices.index(t) for t, w in zip(block, delta) if w)
            rows.append((choice, row))
        if len(direction) > 1:
            return 'outside', 0
        dirs.append(next(iter(direction), 0))
        options.append(rows)
    fixed = matrix_rows(a0 + dirs, r)
    good = 0
    for selected in product(*options):
        merged = list(base)
        bottom = []
        for j, ((choice, row), block) in enumerate(zip(selected, blocks)):
            bottom.append(row | (1 << (r + j)))
            for t, v in zip(block, choice):
                merged[t] = v
        assert tuple(merged) in matches
        actual = columns(faces, indices, [merged[t] for t in indices], tags)
        passes = rank(actual) == r
        assert passes == (rank(fixed + bottom) == r + len(blocks))
        good += passes
    return 'rank-one', good


def good_actual(roots, faces, s):
    nonroots = sorted(set(s).difference(roots))
    tags = {v: 1 << j for j, v in enumerate(nonroots)}
    tags.update(dict.fromkeys(roots, 0))
    cols = columns(faces, range(len(s)), s, tags)
    return rank(cols) == len(s)


def perfect(support):
    owner = {}

    def assign(face, seen):
        for site in sorted(support[face] - seen):
            seen.add(site)
            if site not in owner or assign(owner[site], seen):
                owner[site] = face
                return True
        return False

    if not all(assign(i, set()) for i in range(len(support))):
        return None
    result = [None] * len(support)
    for site, face in owner.items():
        result[face] = site
    return tuple(result)


def support_of(roots, faces, pins):
    allowed = [set(f) - set(roots) for f in faces]
    for f, v in pins.items():
        allowed[f].intersection_update({v})
    if perfect(allowed) is None:
        return None
    supported = []
    for i, sites in enumerate(allowed):
        keep = set()
        for v in sites:
            trial = allowed.copy()
            trial[i] = {v}
            if perfect(trial) is not None:
                keep.add(v)
        supported.append(keep)
    return supported


def path(graph, start, end):
    parent = {start: None}
    queue = [start]
    for v in queue:
        if v == end:
            result = [v]
            while result[-1] != start:
                result.append(parent[result[-1]])
            return result[::-1]
        for w in graph[v]:
            if w not in parent:
                parent[w] = v
                queue.append(w)
    raise AssertionError("supported matching block is not strongly connected")


def flip_list(block, support, base):
    owner = {base[i]: i for i in block}
    graph = {i: sorted(owner[v] for v in support[i] if v != base[i]) for i in block}
    anchor = block[0]
    incoming = {i: path(graph, anchor, i) for i in block}
    outgoing = {i: path(graph, i, anchor) for i in block}
    walks = [incoming[i] + outgoing[i][1:] for i in block]
    walks += [incoming[i] + outgoing[j] for i in block for j in graph[i]]
    choices = {tuple(base[i] for i in block)}
    for walk in walks:
        stack = []
        for v in walk:
            if v in stack:
                pos = stack.index(v)
                cycle = stack[pos:]
                block_sites = {i: base[i] for i in block}
                for u, w in zip(cycle, cycle[1:] + [v]):
                    block_sites[u] = base[w]
                choices.add(tuple(block_sites[i] for i in block))
                stack = stack[:pos + 1]
            else:
                stack.append(v)
    return sorted(choices)


def independent_transversal(fixed, groups, *, partial=False):
    """With partial=True return a maximum independent system of representatives."""
    if rank(fixed) != len(fixed):
        return None
    items = [(j, word, option) for j, group in enumerate(groups) for word, option in group]
    selected = set()

    def independent(indices):
        return rank(fixed + [items[i][1] for i in indices]) == len(fixed) + len(indices)

    while len(selected) < len(groups):
        colors = {items[i][0] for i in selected}
        outside = set(range(len(items))) - selected
        queue = [i for i in outside if items[i][0] not in colors]
        parent = dict.fromkeys(queue)
        for i in queue:
            if i in outside:
                if independent(selected | {i}):
                    while i is not None:
                        selected.symmetric_difference_update({i})
                        i = parent[i]
                    break
                neighbors = [j for j in selected if independent((selected - {j}) | {i})]
            else:
                neighbors = [j for j in outside if items[j][0] == items[i][0]
                             or items[j][0] not in colors]
            for j in neighbors:
                if j not in parent:
                    parent[j] = i
                    queue.append(j)
        else:
            if partial:
                break
            return None
    return {items[i][0]: items[i][2] for i in selected}


def kernel(words):
    pivots = {}
    relations = []
    for i, word in enumerate(words):
        coefficients = 1 << i
        while word:
            lead = word.bit_length()
            if lead not in pivots:
                pivots[lead] = (word, coefficients)
                break
            v, c = pivots[lead]
            word ^= v
            coefficients ^= c
        else:
            relations.append(coefficients)
    return relations


def combine(columns, combination):
    return reduce(xor, (v for i, v in enumerate(columns) if combination >> i & 1), 0)


def contract_invariants(dim, families):
    while True:
        images, residual = [], []
        for choices, matrices in families:
            base = matrices[0]
            stacked = [sum((m[i] ^ w) << (dim * j) for j, m in enumerate(matrices))
                       for i, w in enumerate(base)]
            fixed = kernel(stacked)
            basis = list(fixed)
            free = []
            for i in range(len(base)):
                if rank(basis + [1 << i]) > len(basis):
                    basis.append(1 << i)
                    free.append(i)
            images.extend(combine(base, u) for u in fixed)
            residual.append((choices, [[m[i] for i in free] for m in matrices]))
        if not images:
            return dim, families
        pivots = {}
        for v in images:
            while v and v.bit_length() in pivots:
                v ^= pivots[v.bit_length()]
            if not v:
                return None
            pivots[v.bit_length()] = v
        kept = [i for i in range(dim) if i + 1 not in pivots]

        def project(v):
            for lead, pivot in sorted(pivots.items(), reverse=True):
                if v & (1 << (lead - 1)):
                    v ^= pivot
            return sum(((v >> i) & 1) << j for j, i in enumerate(kept))

        families = [(choices, [[project(v) for v in m] for m in matrices])
                    for choices, matrices in residual]
        dim = len(kept)


def solve(roots, faces, pins):
    support = support_of(roots, faces, pins)
    if support is None:
        return 'no', None
    tags = quotient(roots, faces, support)
    if tags is None:
        return 'no', None
    base = perfect(support)
    blocks = elementary_blocks(support)
    families = []
    for block in blocks:
        choices = flip_list(block, support, base)
        matrices = [columns(faces, block, choice, tags) for choice in choices]
        families.append((choices, matrices))
    reduced = contract_invariants(sum(map(len, blocks)), families)
    if reduced is None:
        return 'no', None
    r, families = reduced
    dirs, menus, a0 = [], [], []
    for j, (choices, matrices) in enumerate(families):
        offset = len(a0)
        baseline = matrices[0]
        a0.extend(baseline)
        moves = [[u ^ v for u, v in zip(m, baseline)] for m in matrices]
        directions = {v for delta in moves for v in delta if v}
        if len(directions) > 1:
            return 'outside', None
        dirs.append(next(iter(directions), 0))
        menu = []
        for delta, choice in zip(moves, choices):
            row = sum(1 << (offset + i) for i, v in enumerate(delta) if v)
            menu.append((row | (1 << (r + j)), choice))
        menus.append(menu)
    picked = independent_transversal(matrix_rows(a0 + dirs, r), menus)
    if picked is None:
        return 'no', None
    word = list(base)
    for j, block in enumerate(blocks):
        for t, v in zip(block, picked[j]):
            word[t] = v
    assert good_actual(roots, faces, word)
    return 'forest', tuple(word)


def barycentric(polygon_faces):
    edges = sorted({tuple(sorted((v, f[(j + 1) % len(f)])))
                    for f in polygon_faces for j, v in enumerate(f)})
    n = max(max(f) for f in polygon_faces) + 1
    black = [(v, n + edges.index(tuple(sorted((v, f[(j + 1) % len(f)])))),
              n + len(edges) + i) for i, f in enumerate(polygon_faces)
             for j, v in enumerate(f)]
    return black[0], black[1:]


def single_pin_parity(faces, matches, good):
    cycles = set()
    for s, t in combinations(matches, 2):
        if any(a == b for a, b in zip(s, t)):
            continue
        inv = {v: i for i, v in enumerate(s)}
        seen = set()
        face = 0
        while face not in seen:
            seen.add(face)
            face = inv[t[face]]
        if len(seen) == len(s):
            cycles.add(tuple(tuple(sorted(pair)) for pair in zip(s, t)))
    for i, f in enumerate(faces):
        for v in f:
            assert sum(s[i] == v for s in good) % 2 == sum(v in h[i] for h in cycles) % 2


def two_grafts(local_roots, local_faces, local_pins):
    roots, faces = bipyramid(2)
    base = next(s for s in states(roots, faces) if good_actual(roots, faces, s))
    pins = dict(enumerate(base))
    fresh = max(max(t) for t in faces) + 1
    # White triangles of the octahedron, each opposite the corresponding black apex.
    for boundary in [(5, 0, 1), (4, 1, 2)]:
        labels = dict(zip(local_roots, boundary))
        for v in sorted(set().union(*map(set, local_faces)) - set(local_roots)):
            labels[v] = fresh
            fresh += 1
        offset = len(faces)
        faces.extend(tuple(labels[v] for v in f) for f in local_faces)
        pins.update({offset + i: labels[v] for i, v in local_pins.items()})
    support = support_of(roots, faces, pins)
    allowed = [tuple(s) for s in support]
    matches = states(roots, allowed)
    assert len(matches) == 4 and sum(good_actual(roots, faces, s) for s in matches) == 1
    assert len(elementary_blocks(support)) == 2
    outcome, witness = solve(roots, faces, pins)
    assert outcome == 'forest' and witness in matches
    return len(matches)


def main():
    for half in range(2, 13):
        roots, faces = bipyramid(half)
        matches = states(roots, faces)
        start = (2 * half + 1,) + tuple(range(2, 2 * half))
        end = tuple(range(2, 2 * half)) + (2 * half + 1,)
        assert start in matches and end in matches and good_actual(roots, faces, start)
        if half % 2 == 0:
            tags = dict.fromkeys(roots, 0)
            tags.update({v: 1 << i for i, v in enumerate(sorted(start))})
            ac = columns(faces, range(len(faces)), start, tags)
            bc = columns(faces, range(len(faces)), end, tags)
            delta = [a ^ b for a, b in zip(ac, bc)]
            assert rank(delta) == len(start) - 1 and all(not v.bit_count() % 2 for v in delta)
            assert reduce(xor, ac).bit_count() % 2 == 1
            assert solve(roots, faces, {})[0] == 'outside'
        assert len(matches) == half
        assert sum(good_actual(roots, faces, s) for s in matches) == 2

    roots, faces = barycentric([(0, 1, 2), (0, 3, 1), (2, 1, 3), (2, 3, 0)])
    matches = states(roots, faces)
    good = {s for s in matches if good_actual(roots, faces, s)}
    assert len(matches) == 16 and len(good) == 4
    single_pin_parity(faces, matches, good)
    pins = {4: 11, 7: 9, 8: 13, 2: 6}
    compatible = [s for s in matches if all(s[i] == v for i, v in pins.items())]
    assert len(compatible) == 2 and len(set(compatible) & good) == 1
    assert pinned_test(roots, faces, compatible) == ('rank-one', 1)
    outcome, witness = solve(roots, faces, pins)
    assert outcome == 'forest' and witness in set(compatible) & good

    counts = {'forest': 0, 'no': 0, 'outside': 0}
    for i, j in combinations(range(len(faces)), 2):
        for v, w in product(faces[i], faces[j]):
            outcome, witness = solve(roots, faces, {i: v, j: w})
            possible = {s for s in good if s[i] == v and s[j] == w}
            if outcome == 'no':
                assert not possible
            if outcome == 'forest':
                assert witness in possible
            counts[outcome] += 1
    assert two_grafts(roots, faces, pins) == 4
    witness_pins = solve(roots, faces, pins)[1]
    print(f"11 bipyramids each have two good states. Tetrahedral trinity: 4/16 good, "
          f"1/2 after the four pins, selected forest {witness_pins}.")
    print('Two grafts: two independent matching blocks, one of four completions passes.')
    print(f"All {sum(counts.values())} two-pin prescriptions: {counts}.")


if __name__ == '__main__':
    main()
