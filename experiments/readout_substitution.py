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


def wedge_cloak(A, r=None):
    n, b = len(A), 6
    type1, type2 = [], []
    for v in range(n*b):
        block, j = divmod(v, b)
        if r is None:
            typ = (1, 2, 3)[j % 3]
            type1.append(typ & 1)
            type2.append(typ >> 1)
        else:
            type1.append(r >> block & 1)
            type2.append(int(j % 3 == 0))
    edges = []
    for u, v in combinations(range(n*b), 2):
        i, j = u//b, v//b
        if i == j:
            flag = (v-u) not in (1,b-1)
        else:
            flag = ((A[i] >> j & 1) ^ (type1[u] & type2[v]) ^
                    (type1[v] & type2[u]))
        if flag:
            edges.append((u,v))
    types = [sum(bit << v for v,bit in enumerate(a)) for a in (type1,type2)]
    return graph(n*b, edges), types


def cloak_tests():
    cases = 0
    n = 2
    for edge in ([], [(0,1)]):
        A = graph(n, edge)
        for r in (None, 1, 2, 3):
            H, types = wedge_cloak(A, r)
            target = {y for y in range(4) if legal(A,y) and
                      (r is None or not parity(r & y))}
            actual = {linear([63,63 << 6], x) for x in range(1 << 12)
                      if legal(H,x) and not linear(types,x)}
            assert actual == target
            prime = all(not rank_one_ports(H,s) for s in range(2,4095,2)
                        if 2 <= s.bit_count() <= 10)
            assert prime == (r is None or r == 3)
            cases += 1
    # All three- and four-site graphs and every nonempty homogeneous row, testing
    # all whole-block cuts against the component criterion without enumerating words.
    cuts = 0
    for n in (3,4):
        pairs = list(combinations(range(n), 2))
        full = (1 << n)-1
        for m in range(1 << len(pairs)):
            A = graph(n,[pairs[i] for i in positions(m)])
            for r in range(1, full+1):
                H, _ = wedge_cloak(A,r)
                unseen = full ^ r
                good = True
                while unseen:
                    part = unseen & -unseen
                    while True:
                        extension = part
                        for u in positions(part):
                            extension |= A[u] & unseen
                        if part == extension:
                            break
                        part = extension
                    unseen ^= part
                    good &= any(A[u] & r not in (0, r) for u in positions(part))
                for s in range(1, full):
                    shore = sum(63 << (6*i) for i in positions(s))
                    rows = {H[v] & ~shore for v in positions(shore)} - {0}
                    if len(rows) <= 1:
                        assert not good
                        break
                else:
                    assert good
                cuts += 1
    return cases, cuts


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
          f"{planted()} exact mixed-column block projections, cloak checks {cloak_tests()}.")


if __name__ == '__main__':
    main()
