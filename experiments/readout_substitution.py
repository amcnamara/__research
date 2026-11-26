"""Check affine induced-even maps, their cut certificates, and block reconstruction."""
from itertools import combinations, product
from random import Random


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def parity(mask):
    return mask.bit_count() & 1


def graph(n, edges):
    rows = [0] * n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def linear(rows, mask):
    return sum(parity(row & mask) << i for i, row in enumerate(rows))


def legal(rows, mask):
    return not mask & linear(rows, mask)


def cut_sides(H, A, P, c):
    """Empty result on failure, otherwise witness shores avoiding vertex zero (connected H)."""
    n, m = len(A), len(H)
    d = linear(A, c)
    if c & d:
        return None
    pcols = [linear(P, 1 << u) for u in range(m)]
    qcols = [linear(A, p) for p in pcols]
    if any((c ^ p) & (d ^ q) for p, q in zip(pcols, qcols)):
        return None
    potentials = [None] * m
    potentials[0] = 0
    todo = [0]
    while todo:
        u = todo.pop()
        for v in positions(H[u]):
            delta = (pcols[u] & qcols[v]) ^ (pcols[v] & qcols[u])
            new = potentials[u] ^ delta
            if potentials[v] is None:
                potentials[v] = new
                todo.append(v)
            elif potentials[v] != new:
                return None
    assert None not in potentials
    for u, v in combinations(range(m), 2):
        if H[u] >> v & 1 == 0 and (pcols[u] & qcols[v]) ^ (pcols[v] & qcols[u]):
            return None
    return [sum((z >> i & 1) << u for u, z in enumerate(potentials)) for i in range(n)]


def rank_one_ports(rows, S):
    full = (1 << len(rows)) - 1
    right = {rows[u] & (full ^ S) for u in positions(S)} - {0}
    if len(right) != 1:
        return None
    left = sum(1 << u for u in positions(S) if rows[u] & ~S)
    return left, right.pop()


def crossing_test():
    n = 5
    full = (1 << n) - 1
    edges = list(combinations(range(n), 2))
    tested = 0
    for word in range(1 << len(edges)):
        rows = graph(n, [edges[i] for i in positions(word)])
        connected = {0}
        while True:
            enlarged = connected.union(*(set(positions(rows[u])) for u in connected))
            if enlarged == connected:
                break
            connected = enlarged
        if len(connected) < n:
            continue
        cuts = []
        for s in range(2, full, 2):
            pq = rank_one_ports(rows, s)
            if pq:
                x, z = pq
                cuts.append((s, {x, z, x ^ z}))
        for (s, U), (t, V) in combinations(cuts, 2):
            if s & t and s & ~t and t & ~s and full & ~s & ~t:
                assert U & V
                tested += 1
    return tested


def planted():
    rng = Random(161)
    base = graph(5, [(i, (i+1) % 5) for i in range(5)])
    sizes = [2,1,2,1,2]
    checks = 0
    for _ in range(24):
        blocks, active = [], []
        offset = 0
        for size in sizes:
            blocks.append(((1 << size)-1) << offset)
            active.append(rng.randrange(1, 1 << size) << offset)
            offset += size
        H = [0] * offset
        for i, b in enumerate(blocks):
            for u, v in combinations(positions(b), 2):
                if rng.randrange(2):
                    H[u] |= 1 << v
                    H[v] |= 1 << u
            # Ensure the block is connected when it contains an inactive vertex.
            if active[i] != b and sizes[i] == 2:
                u, v = positions(b)
                H[u] |= 1 << v
                H[v] |= 1 << u
            for u in positions(active[i]):
                for j in positions(base[i]):
                    H[u] |= active[j]
        A, P, c = list(base), active[:], 0
        for step in range(8):
            sides = cut_sides(H, A, P, c)
            assert sides is not None
            full = (1 << len(H))-1
            assert [s ^ (full if b & 1 else 0) for s,b in zip(sides, blocks)] == blocks
            ys = {linear(P, x) ^ c for x in range(1 << len(H)) if legal(H, x)}
            assert ys == {y for y in range(1 << len(A)) if legal(A, y)}
            checks += 1
            v = rng.randrange(len(A))
            nbr = A[v]
            for u in positions(nbr):
                A[u] ^= nbr ^ (1 << u)
            newrow = P[v]
            for u in positions(nbr):
                newrow ^= P[u]
            P[v] = newrow
            c ^= (1 ^ parity(c & nbr)) << v
    return checks


def binary_rank(rows):
    pivots = {}
    for value in rows:
        while value:
            bit = value.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = value
                break
            value ^= pivots[bit]
    return len(pivots)


def marked_host(A, block_size):
    n = len(A)
    blocks = [((1 << block_size) - 1) << (i * block_size) for i in range(n)]
    marker = sum(1 << v for v in range(n * block_size) if v % block_size % 3 == 0)
    rows = [0] * (n * block_size)
    for u, v in combinations(range(n * block_size), 2):
        i, j = u // block_size, v // block_size
        if i == j:
            adjacent = v - u not in (1, block_size - 1)
        else:
            adjacent = (A[i] >> j & 1) ^ ((marker >> u & 1) & (marker >> v & 1))
        if adjacent:
            rows[u] |= 1 << v
            rows[v] |= 1 << u
    return rows, blocks, marker


def marker_checks():
    # Size six permits enumerating words and cuts. Size 24 is used for cancellation.
    image_checks = rank_checks = split_checks = rotations = 0
    for n in (1, 2, 3, 4):
        pairs = list(combinations(range(n), 2))
        for edges in range(1 << len(pairs)):
            A = graph(n, [pairs[i] for i in positions(edges)])
            H, blocks, marker = marked_host(A, 6)
            if n <= 3:
                actual = [set(), set()]
                for x in range(1 << len(H)):
                    if legal(H, x):
                        actual[parity(x & marker)].add(linear(blocks, x))
                assert actual[0] == set(range(1 << n))
                assert actual[1] == {y for y in range(1 << n) if legal(A, y)}
                image_checks += 1
            for side in range(1, (1 << n) - 1):
                shore = sum(blocks[i] for i in positions(side))
                host_rank = binary_rank(H[u] & ~shore for u in positions(shore))
                src_rank = binary_rank(A[u] & ~side for u in positions(side))
                assert host_rank == 1 + src_rank
                rank_checks += 1
            if n <= 2:
                for side in range(2, (1 << len(H)) - 1, 2):
                    if not 2 <= side.bit_count() <= len(H) - 2:
                        continue
                    rank = binary_rank(H[u] & ~side for u in positions(side))
                    if rank < 2:
                        assert n == 2 and not edges and side == blocks[1]
                    split_checks += 1
    for edges in range(8):
        pairs = list(combinations(range(3), 2))
        A = graph(3, [pairs[i] for i in positions(edges)])
        H, blocks, marker = marked_host(A, 24)
        for block in blocks:
            points = list(positions(block))
            turn = dict(zip(points, points[3:] + points[:3]))
            rotation = [turn.get(v, v) for v in range(len(H))]
            for u, v in combinations(range(len(H)), 2):
                assert (H[u] >> v & 1) == (H[rotation[u]] >> rotation[v] & 1)
            assert all((marker >> v & 1) == (marker >> rotation[v] & 1)
                       for v in range(len(H)))
            rotations += 1
    return image_checks, rank_checks, split_checks, rotations


def projected_marker_pair():
    A = [26, 5, 2, 1, 1]
    valid = [y for y in range(32) if legal(A, y)]
    samples = []
    for rows, forbidden in (([2, 8, 16], set()), ([3, 4, 8], {7})):
        original = {linear(rows, y) for y in valid}
        assert original == set(range(8)) - forbidden
        samples.append(set(range(8)) | {s | 8 for s in original})
    for kernel in range(1, 16):
        quotients = [{min(v, v ^ kernel) for v in sample} for sample in samples]
        assert quotients[0] == quotients[1] and len(quotients[0]) == 8
    return 15


def main():
    H = graph(4, [(0,1),(1,2),(2,3)])
    count = accepted = 0
    for A in (graph(2, [(0,1)]), graph(3, [(0,1),(1,2)])):
        valid = [x for x in range(16) if legal(H, x)]
        for P in product(range(16), repeat=len(A)):
            images = [linear(P, x) for x in valid]
            for c in range(1 << len(A)):
                sound = all(legal(A, y ^ c) for y in images)
                assert (cut_sides(H, A, P, c) is not None) == sound
                count += 1
                accepted += sound
    print(f"{count} affine maps ({accepted} sound), {crossing_test()} crossing split pairs, "
          f"{planted()} exact mixed-column block projections.")
    images, ranks, splits, rotations = marker_checks()
    print(f"Odd marker: {images} exact images, {ranks} cross-rank increments, "
          f"{splits} cuts, {rotations} independent 24-cycle rotations, "
          f"{projected_marker_pair()} identical rank-three quotients.")


if __name__ == '__main__':
    main()
