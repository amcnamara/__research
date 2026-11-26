"""Bit-parallel terminal Pfaffians for prime-graph modular-cancellation examples."""

from functools import lru_cache
from itertools import combinations
from random import Random


def bits(mask):
    while mask:
        small = mask & -mask
        yield small.bit_length() - 1
        mask ^= small


def graph_rows(n, edges):
    rows = [0] * n
    for i, j in edges:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    return rows


def canonical_cut_rank(rows, shore):
    full = (1 << len(rows)) - 1
    basis = {}
    for i in bits(shore):
        v = rows[i] & (full ^ shore)
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def prime(rows):
    n = len(rows)
    return all(canonical_cut_rank(rows, shore) >= 2
               for shore in range(1, (1 << n) - 1, 2) if 2 <= shore.bit_count() <= n - 2)


def connectivity(rows):
    n = len(rows)
    for k in range(n):
        for gone in combinations(range(n), k):
            survive = (1 << n) - 1 - sum(1 << i for i in gone)
            seen = frontier = survive & -survive
            while frontier:
                step = 0
                for i in bits(frontier):
                    step |= rows[i]
                frontier = step & survive & ~seen
                seen |= frontier
            if seen != survive:
                return k
    return n - 1


class Profiles:
    def __init__(self, rows):
        self.n = n = len(rows)
        self.size = 1 << n
        self.positive = [((1 << self.size) - 1) // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
        coeffs = [1]
        for s in range(1, self.size):
            i = (s & -s).bit_length() - 1
            rest = s ^ (1 << i)
            coeffs.append(sum(coeffs[rest ^ (1 << j)] for j in bits(rest & rows[i])) % 2)
        packed = bytearray((self.size + 7) // 8)
        for i, value in enumerate(coeffs):
            packed[i >> 3] |= value << (i % 8)
        self.base = int.from_bytes(packed, "little")
        self.one = lru_cache(maxsize=5000)(lambda w: self.wedge(self.base, w))

    def wedge(self, word, row):
        result = 0
        for i in bits(row):
            result ^= (word << (1 << i)) & self.positive[i]
        return result

    def sets(self, a, b, c):
        fa, fb, fc = self.one(a), self.one(b), self.one(c)
        fab, fac, fbc = self.wedge(fa, b), self.wedge(fa, c), self.wedge(fb, c)
        fabc = self.wedge(fab, c)
        p, q = self.base | fb, fbc | fc
        u, v = fab | (fa ^ fb), fac | (fabc ^ fc)
        return (p | q, (p ^ u) | (q ^ v),
                (p ^ v) | (q ^ u ^ v), (p ^ u ^ v) | (q ^ u), u | v)


def legal(rows, word):
    return all(not (rows[i] & word).bit_count() % 2 for i in bits(word))


def sign(word, forms):
    return sum(((word & row).bit_count() % 2) << i for i, row in enumerate(forms))


def complement_cycle(n):
    return graph_rows(n, [(i, j) for i, j in combinations(range(n), 2)
                          if j - i not in (1, n - 1)])


def allowed(profile, gone=(), forced=()):
    mask = (1 << profile.size) - 1
    for i in gone:
        mask &= ~profile.positive[i]
    for i in forced:
        mask &= profile.positive[i]
    return mask


def direct_small():
    from modular_principal_isolation import mask_counts
    g = complement_cycle(8)
    assert prime(g) and connectivity(g) == 5
    pf = Profiles(g)
    for forms, counts, expected in (
        ((36, 115, 14), (184, 168, 208, 200, 168), 48),
        ((50, 78, 125), (200, 128, 200, 144, 128), 0),
    ):
        sets = pf.sets(*forms)
        d = sets[1] & ~sets[0]
        assert counts == tuple(s.bit_count() for s in sets)
        assert d.bit_count() == expected
        witnesses = [w for w in range(256) if legal(g, w) and sign(w, forms) == 1]
        assert bool(expected) == (12 in witnesses) == bool(witnesses)
        assert all(not (d & allowed(pf, (i,))).bit_count() % 2 for i in range(8))
        if expected:
            assert (d & allowed(pf, (0, 4))).bit_count() == 15
        mat = [[g[i] >> j & 1 for j in range(8)] for i in range(8)]
        case_labels = [sign(1 << j, forms) for j in range(8)]
        residues, discrepancies, full = mask_counts(mat, case_labels)
        for a in range(256):
            filt = allowed(pf, bits(255 ^ a))
            assert tuple(full[a]) == tuple((s & filt).bit_count() for s in sets)
            assert discrepancies[a] == (d & filt).bit_count()
            assert residues[a] == tuple(v % 8 for v in full[a])
    tiny = [46, 57, 81, 83, 110, 19, 28]
    assert prime(tiny) and connectivity(tiny) == 3
    tiny_pf = Profiles(tiny)
    matrix = [[tiny[i] >> j & 1 for j in range(7)] for i in range(7)]
    for forms, exact_count, raw, witnesses in (
        ((65, 126, 46), 12, [80, 72, 72, 72, 72], [1, 11, 35]),
        ((32, 51, 15), 0, [96, 48, 96, 96, 48], []),
    ):
        coeff = tiny_pf.sets(*forms)
        d = coeff[1] & ~coeff[0]
        _, counts, direct = mask_counts(matrix, [sign(1 << i, forms) for i in range(7)])
        assert raw == direct[-1] == [s.bit_count() for s in coeff]
        assert counts[-1] == d.bit_count() == exact_count
        assert witnesses == [w for w in range(128) if legal(tiny, w) and sign(w, forms) == 1]
        for a in range(128):
            filt = allowed(tiny_pf, bits(127 ^ a))
            assert direct[a] == [(s & filt).bit_count() for s in coeff]
            assert counts[a] == (d & filt).bit_count()
        assert all(not (d & allowed(tiny_pf, (i,))).bit_count() % 2 for i in range(7))
    return 768


def fiber_scalar(n):
    def power_trace(weight):
        t = [[1, weight, 0], [1, 0, weight], [weight, 0, 0]]
        a = [[int(i == j) for j in range(3)] for i in range(3)]
        for _ in range(n):
            a = [[sum(x*y for x, y in zip(row, col)) for col in zip(*t)] for row in a]
        return sum(a[i][i] for i in range(3))
    # Full even set contributes one when 3 does not divide n, otherwise
    # remove the three all-ones cyclic state assignments.
    return (power_trace(1) + power_trace(-1)) // 2 + (1 if n % 3 else -3)


def factor_check():
    rng = Random(732)
    checks = 0
    for size in (8, 16):
        fixed = 3 if size == 8 else 2
        ordinary = complement_cycle(size)
        boundary = graph_rows(fixed, [(i, j) for i, j in combinations(range(fixed), 2)
                                      if rng.randrange(2)])
        pfix = Profiles(boundary)
        moving = Profiles(ordinary)
        scalar = moving.base.bit_count()
        assert scalar == fiber_scalar(size)
        for _ in range(4):
            k = size // 8
            outside = [rng.randrange(8) for _ in range(fixed)]
            repeated = [rng.randrange(8) for _ in range(k)]
            labels = outside + [repeated[i % k] for i in range(size)]
            forms = [sum(((w >> b) & 1) << j for j, w in enumerate(labels)) for b in range(3)]
            g = boundary.copy() + [row << fixed for row in ordinary]
            links = [[rng.randrange(2) for _ in range(k)] for i in range(fixed)]
            for i in range(fixed):
                for j in range(size):
                    if links[i][j % k]:
                        g[i] |= 1 << (fixed + j)
                        g[fixed + j] |= 1 << i
            pf = Profiles(g)
            all_sets = pf.sets(*forms)
            fix_sets = pfix.sets(*(row & ((1 << fixed) - 1) for row in forms))
            for gone in range(1 << fixed):
                for forced in range(1 << fixed):
                    if gone & forced:
                        continue
                    full_filter = allowed(pf, bits(gone), bits(forced))
                    small_filter = allowed(pfix, bits(gone), bits(forced))
                    for original, quotient in zip(all_sets, fix_sets):
                        assert ((original & full_filter).bit_count() -
                                scalar * (quotient & small_filter).bit_count()) % 8 == 0
                    checks += 1
    assert fiber_scalar(24) == 1122880
    return checks


if __name__ == '__main__':
    print("direct five-count tables and discrepancies on ordinary deletions:", direct_small())
    print("cyclic factor checks with arbitrary exterior pins:", factor_check())
    print("exact moving scalar on the 24-vertex block:", fiber_scalar(24))
