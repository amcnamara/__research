"""Check the mixed-minor certificates directly from graph and binary ranks."""


def pivots(cols):
    basis = {}
    for col in cols:
        while col:
            bit = col.bit_length()-1
            if bit not in basis:
                basis[bit] = col
                break
            col ^= basis[bit]
    return basis


def rank(cols):
    return len(pivots(cols))


def remainder(col, basis):
    for bit in sorted(basis, reverse=True):
        if col >> bit & 1:
            col ^= basis[bit]
    return col


def normals(n):
    spokes = [1 << i for i in range(n)]
    rims = [spokes[i] ^ spokes[(i+1) % n] for i in range(n)]
    readout = (5, (1 << n)-1 ^ ((n % 2) << 2))
    return list(zip(spokes, spokes[1:]+spokes[:1])) + [readout], set(spokes+rims) | {
        readout[0], readout[1], readout[0] ^ readout[1]}


def graphic_rank(mask):
    # K_3,3 edges in right-vertex-major order. Count connected components.
    comp = list(range(6))
    for i in range(9):
        if mask >> i & 1:
            a, b = comp[i % 3], comp[3+i//3]
            comp = [a if c == b else c for c in comp]
    return 6-len(set(comp))


def indices(mask, seq):
    return [s for i, s in enumerate(seq) if mask >> i & 1]


def certificate(contract, keep, expected):
    _, columns = normals(5)
    assert set(contract+keep) <= columns and not set(contract) & set(keep)
    for mask in range(1 << len(keep)):
        assert rank(contract + indices(mask, keep))-rank(contract) == expected(mask)


def fano_labels(images):
    basis = list(pivots(images).values())
    assert len(basis) == 3
    coordinates = {}
    for labels in range(8):
        v = 0
        for col in indices(labels, basis):
            v ^= col
        coordinates[v] = labels
    result = [coordinates[c] for c in images]
    assert set(result) == set(range(1, 8))
    return result


def check_minors():
    c1 = [1, 2, 8, 5, 6, 12, 24, 27, 17]
    c2 = [3, 6, 5, 16, 12, 30, 17, 8, 27]
    certificate([], c1, graphic_rank)
    certificate([2], c2, lambda mask: mask.bit_count() - 5 + graphic_rank(511 ^ mask))

    c3 = [3, 8, 6, 17, 24, 27, 30]
    fano = fano_labels([remainder(c, pivots([1, 12])) for c in c3])
    certificate([1, 12], c3, lambda mask: rank(indices(mask, fano)))

    c4 = [3, 6, 8, 12, 17, 27, 30]
    images = [c & ~1 for c in c4]
    plane = {v for v in range(0, 32, 2) if (v & 26).bit_count() % 2}
    missing, = plane - set(images)
    fano = fano_labels([v ^ missing for v in images])
    certificate([1], c4, lambda mask: mask.bit_count()-3+rank(indices(127 ^ mask, fano)))
    return 2*512 + 2*128


def check_contraction():
    for n in range(6, 101):
        _, cols = normals(n)
        # Coordinate 3 projects to coordinate 2. Higher indices shift down.
        image = {(col & 7) ^ ((col & 8) >> 1) ^ ((col >> 4) << 3) for col in cols}
        assert image - {0} == normals(n-1)[1]
    return 95


def check_cores():
    subsets = assignments = 0
    for n in range(5, 13):
        sites, _ = normals(n)
        for mask in range(1, 1 << (n+1)):
            selected = indices(mask, sites)
            actual = rank([v for pair in selected for v in pair])
            floor = min(len(selected)+1, n)
            assert actual >= floor
            subsets += 1
        for y in range(1 << n):
            live = all(not (y >> i & 1) or (y >> ((i+1) % n) & 1)
                       for i in range(n))
            assert not (live and any((p & y).bit_count() % 2 for p in sites[-1]))
            assignments += 1
    return subsets, assignments


if __name__ == '__main__':
    print('minor subset ranks:', check_minors())
    print('contractions:', check_contraction())
    print('core subset ranks and binary assignments:', *check_cores())
