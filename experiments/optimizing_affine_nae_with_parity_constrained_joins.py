"""Exact finite controls for planar joins with global XOR labels and NAE costs."""

from collections import Counter
from itertools import combinations

from boundary_spin_word import pfaffian


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def decorate(rotations, boundary):
    """Each edge id occurs twice in the cyclic lists, also for a loop."""
    edges = []
    ports = {}
    size = 0
    for vertex, incidences in enumerate(rotations):
        previous_right = None
        for edge_id in incidences:
            left, port, right = range(size, size + 3)
            size += 3
            edges.extend(((left, port), (left, right), (port, right)))
            if previous_right is not None:
                edges.append((previous_right, left))
            previous_right = right
            ports.setdefault(edge_id, []).append(port)
        if len(incidences) % 2 != (boundary >> vertex & 1):
            edges.append((previous_right, size))
            size += 1
    connectors = {}
    for index in range(len(ports)):
        a, b = ports[index]
        connectors[len(edges)] = index
        edges.append(tuple(sorted((a, b))))
    return size, edges, connectors


def perfect_matchings(size, edges):
    adjacent = [[] for _ in range(size)]
    for i, (a, b) in enumerate(edges):
        adjacent[a].append((b, i))
        adjacent[b].append((a, i))

    def descend(free, chosen):
        if not free:
            yield chosen
            return
        v = (free & -free).bit_length() - 1
        for u, i in adjacent[v]:
            if free >> u & 1:
                yield from descend(free ^ (1 << v) ^ (1 << u), chosen | (1 << i))
    return list(descend((1 << size) - 1, 0))


def common_sign_orientation(edges, matchings):
    """Solve the small fixture's crossing-sign equations once for all twists/pins."""
    pivots = {}
    for matching in matchings:
        pairs = sorted(edge for i, edge in enumerate(edges) if matching >> i & 1)
        crossings = sum(a < c < b < d for (a, b), (c, d) in combinations(pairs, 2))
        row = (matching << 1) | (crossings % 2)
        while row:
            pivot = row.bit_length() - 1
            assert pivot > 0, "fixture has no orientation with every term positive"
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    signs = 0
    for pivot, row in sorted(pivots.items()):
        if ((row >> 1) & signs).bit_count() % 2 != row & 1:
            signs |= 1 << (pivot - 1)
    return signs


def join_control(rotations, boundary, weights, labels, label_bits):
    m = len(weights)
    size, edges, connectors = decorate(rotations, boundary)
    matchings = perfect_matchings(size, edges)
    projections = [sum(1 << j for i, j in connectors.items() if matching >> i & 1)
                   for matching in matchings]
    vertex_masks = [xor(1 << i for i in incidences) for incidences in rotations]
    legal = [word for word in range(1 << m)
             if all((word & mask).bit_count() % 2 == (boundary >> v & 1)
                    for v, mask in enumerate(vertex_masks))]
    assert sorted(projections) == legal
    signs = common_sign_orientation(edges, matchings)
    bins = 1 << label_bits
    radix = 1 << (m + 1)  # Every nonnegative coefficient is at most 2**m.

    def direct_cost(word):
        return sum(w for i, w in enumerate(weights) if word >> i & 1)

    def distributions(pins):
        twists = []
        for character in range(bins):
            matrix = [[0] * size for _ in range(size)]
            required_ports = {edges[i][0] for i, j in connectors.items() if pins.get(j) == 1}
            for i, (a, b) in enumerate(edges):
                factor = (-1) ** (signs >> i & 1)
                if i in connectors:
                    j = connectors[i]
                    if pins.get(j) == 0:
                        continue
                    factor *= radix ** weights[j]
                    factor *= (-1) ** ((labels[j] & character).bit_count() % 2)
                elif a in required_ports or b in required_ports:
                    continue
                matrix[a][b], matrix[b][a] = factor, -factor
            twists.append(pfaffian(matrix))
        result = []
        for target in range(bins):
            total = sum((-1) ** ((target & h).bit_count() % 2) * value
                        for h, value in enumerate(twists))
            packed, remainder = divmod(total, bins)
            assert not remainder and packed >= 0
            counts = Counter()
            cost = 0
            while packed:
                packed, digit = divmod(packed, radix)
                if digit:
                    counts[cost] = digit
                cost += 1
            result.append(counts)
        return result

    truth = [Counter() for _ in range(bins)]
    for word in legal:
        target = xor(label for i, label in enumerate(labels) if word >> i & 1)
        truth[target][direct_cost(word)] += 1
    found = distributions({})
    assert found == truth
    witnesses = {}
    for target, counts in enumerate(found):
        if not counts:
            continue
        optimum = min(counts)
        pins = {}
        for i in range(m):
            pins[i] = 0
            if not distributions(pins)[target][optimum]:
                pins[i] = 1
        word = sum(value << i for i, value in pins.items())
        assert word in legal and direct_cost(word) == optimum
        assert xor(label for i, label in enumerate(labels) if word >> i & 1) == target
        witnesses[target] = word
    return len(matchings), found, witnesses


def multigraph_control():
    # Two parallel 0--1 edges and a loop at vertex 2.
    rotations = [[0, 1, 3], [1, 0, 2], [2, 3, 4, 4]]
    checked = 0
    sectors = 0
    empty = 0
    for boundary in (0, 3, 5, 6):
        count, found, _ = join_control(rotations, boundary, [0, 2, 1, 3, 1],
                                        [1, 1, 2, 4, 3], 3)
        checked += count
        sectors += len(found)
        empty += sum(not c for c in found)
    assert empty
    return checked, sectors, empty


def native_control():
    rows = [(1, -2, 4), (1, -2, -3), (1, -2, 3), (2, -3, 4),
            (1, 2, -3), (2, 3, -4), (1, -2, -4)]
    pairs = list(combinations(range(4), 2))
    costs = [[0, 0] for _ in pairs]
    for row in rows:
        for a, b in combinations(row, 2):
            edge = pairs.index(tuple(sorted((abs(a) - 1, abs(b) - 1))))
            costs[edge][int((a < 0) != (b < 0))] += 1
    offset = sum(min(cost) for cost in costs)
    flip = sum((hi < lo) << i for i, (lo, hi) in enumerate(costs))
    weights = [abs(hi - lo) for lo, hi in costs]
    labels = [int(edge == (0, 3)) | (int(edge in ((0, 1), (2, 3))) << 1)
              for edge in pairs]
    # In a tetrahedral embedding the edge dual to ij joins the two other sites.
    dual_pairs = [tuple(sorted(set(range(4)) - set(edge))) for edge in pairs]
    neighbors = [[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]]
    rotations = [[dual_pairs.index(tuple(sorted((v, u)))) for u in around]
                 for v, around in enumerate(neighbors)]
    boundary = sum((sum(flip >> i & 1 for i in around) % 2) << v
                   for v, around in enumerate(rotations))
    shift = xor(label for i, label in enumerate(labels) if flip >> i & 1)
    count, found, witnesses = join_control(rotations, boundary, weights, labels, 2)

    def loss(word):
        return sum(len({(word >> (abs(i) - 1) & 1) ^ (i < 0) for i in row}) == 1
                   for row in rows)

    # Absolute pin x_0=1 fixes the common flip. The two additional affine
    # observations are x_0+x_3 and the parity of all four bits.
    brute = [Counter() for _ in range(4)]
    for word in range(1, 16, 2):
        target = (1 ^ (word >> 3 & 1)) | ((word.bit_count() % 2) << 1)
        brute[target][loss(word)] += 1
    summary = []
    for target in range(4):
        costs = found[target ^ shift]
        assert {offset + cost: mult for cost, mult in costs.items()} == {
            len(rows) + 2 * v: mult for v, mult in brute[target].items()}
        q = witnesses[target ^ shift] ^ flip
        word = 1 | sum((1 ^ (q >> pairs.index((0, j)) & 1)) << j for j in range(1, 4))
        assert ((1 ^ (word >> 3 & 1)) | ((word.bit_count() % 2) << 1)) == target
        assert loss(word) == min(brute[target])
        summary.append((loss(word), brute[target][loss(word)]))
    return count, summary


def tree_control():
    # Each module is two triangle cycles. Its local cycle bits are a_i,b_i,
    # with a_i+b_i shared across modules. Three independent pins enforce this.
    code = set()
    all_syndromes = set()
    for native in range(256):
        bits = [native >> i & 1 for i in range(8)]
        label = [bits[2*i] ^ bits[2*i + 1] for i in range(4)]
        syndrome = tuple(a ^ b for a, b in zip(label, label[1:]))
        all_syndromes.add(syndrome)
        if not any(syndrome):
            code.add(sum(value * (7 << (3*i)) for i, value in enumerate(bits)))
    assert len(all_syndromes) == 8 and len(code) == 32

    def module(start):
        # Interleave the two cycles inside each block to exercise width two.
        return (((start, start+3), (start+1, start+4)), (start+2, start+5))

    tree = ((module(0), module(6)), (module(12), module(18)))
    n = 24
    weights = [(i * i + i // 3) % 6 for i in range(n)]
    shifts = [0, (1 << n)-1, 0x453bac, 0x060188, 0x00f778]
    width = 0
    profiles = 0
    for shift in shifts:
        def recurse(block):
            nonlocal width, profiles
            leaf = isinstance(block, int)
            if leaf:
                mask = 1 << block
            else:
                left_mask, left = recurse(block[0])
                right_mask, right = recurse(block[1])
                assert not left_mask & right_mask
                mask = left_mask | right_mask

            # The states are the distinct cosets of C[S] in the shifted
            # projection. Use the smallest global bit mask as a representative.
            shortened = [word for word in code if word & ~mask == 0]
            projections = {(word ^ shift) & mask for word in code}
            state = {pattern: min(pattern ^ h for h in shortened) for pattern in projections}
            table = {}
            if leaf:
                for pattern, rep in state.items():
                    cost = weights[block] if pattern else 0
                    table.setdefault(rep, Counter())[cost] += 1
            else:
                for a, a_counts in left.items():
                    for b, b_counts in right.items():
                        joined = a | b
                        if joined not in state:
                            continue
                        counts = table.setdefault(state[joined], Counter())
                        for i, count_i in a_counts.items():
                            for j, count_j in b_counts.items():
                                counts[i+j] += count_i * count_j

            direct = {}
            for pattern in projections:
                cost = sum(w for i, w in enumerate(weights) if pattern >> i & 1)
                direct.setdefault(state[pattern], Counter())[cost] += 1
            assert table == direct
            assert len(table) == len(projections) // len(shortened)
            width = max(width, len(table).bit_length()-1)
            profiles += len(table)
            return mask, table

        root_mask, root = recurse(tree)
        assert root_mask == (1 << n)-1 and len(root) == 1
        assert sum(next(iter(root.values())).values()) == len(code)
    assert width == 2
    return profiles, width, len(shifts)


if __name__ == '__main__':
    matches, sectors, empty = multigraph_control()
    print(f'{matches} multigraph matches, {sectors} exact parity-cost profiles, {empty} empty')
    matches, summary = native_control()
    print(f'{matches} pinned tetrahedral cuts; native (minimum, count) by affine label: {summary}')
    profiles, width, shifts = tree_control()
    print(f'{profiles} exact tree-state cost profiles at {shifts} shifts; width {width}, global pin rank 3')
