"""Check when constant products can have sufficient image dimension.

B is an annihilator, recorded by bivectors omitted from the dual space.
The rank of the image bound is computed by contraction against every
alternating triple allowed by B. The cubic and quartic comparisons below
use Boolean polynomial calculus, without such a rank oracle.
"""

from itertools import combinations

from comparing_all_graded_rows_of_the_old_measurement_test import Cube, inside, ones


class Space:
    def __init__(self):
        self.rows = {}

    def reduce(self, x):
        y = 0
        while x:
            i = x.bit_length() - 1
            if i in self.rows:
                x ^= self.rows[i]
            else:
                x ^= 1 << i
                y |= 1 << i
        return y

    def add(self, x):
        x = self.reduce(x)
        if x:
            self.rows[x.bit_length() - 1] = x

    def __len__(self):
        return len(self.rows)


def omitted(n, drop):
    # Omit p*f_i + q*f_(i+1). If drop, keep the middle one too.
    pairs = list(combinations(range(n), 2))
    ids = {c: i for i, c in enumerate(pairs)}
    B = [(1 << ids[(0, i)]) | (1 << ids[(1, i + 1)]) for i in range(2, n - 1)]
    if drop:
        del B[len(B) // 2]
    return B


def bounds(n, B):
    pairs = list(combinations(range(n), 2))
    triples = {s: i for i, s in enumerate(combinations(range(n), 3))}

    def wedge(v, i):
        return sum(
            1 << triples[tuple(sorted((*pairs[j], i)))]
            for j in ones(v)
            if i not in pairs[j]
        )

    images = Space()
    for v in B:
        for i in range(n):
            images.add(wedge(v, i))
    lin = Space()
    for j in range(len(pairs)):
        lin.add(
            sum(images.reduce(wedge(1 << j, i)) << (i * len(triples)) for i in range(n))
        )
    return len(images), len(pairs) - len(B) - len(lin)


def rank(U):
    r = Space()
    for u in U:
        r.add(u)
    return len(r)


def check_ranks(n, B):
    # A full support, and no nonzero decomposable element of B.
    pairs = list(combinations(range(n), 2))

    def columns(e):
        A = [0] * n
        for j in ones(e):
            a, b = pairs[j]
            A[a] ^= 1 << b
            A[b] ^= 1 << a
        return A

    assert rank([v for e in B for v in columns(e)]) == n
    for i in range(1, 1 << len(B)):
        assert rank(columns(sum(B[j] for j in ones(i)))) == 4


def pc_pressure(t, d):
    # y=(p,q,f_1,...,f_t) and a second unconstrained vector z.
    # Rows are y wedge z, reduced to the selected coordinates.
    n = t + 2
    C = Cube(2 * n, d)

    def pair(i, j):
        return C.mul(1 << (i + 1), n + j) ^ C.mul(1 << (j + 1), n + i)

    clique = [pair(i, j) for i, j in combinations(range(2, n), 2)]
    cross = (
        [pair(1, 2)]
        + [pair(0, i) ^ pair(1, i + 1) for i in range(2, n - 1)]
        + [pair(0, n - 1), pair(0, 1)]
    )
    # First two cross labels vanish. Each nonzero later label alone
    # forces f1=0 by degree four.
    witnesses = []
    for j, obs in enumerate(cross[2:], 2):
        rows = C.close(clique + cross[:2] + [obs ^ 1])
        witnesses.append((j, inside(8, rows), inside(1, rows)))
        assert inside(8, rows) == (d >= 4) and not inside(1, rows)
    return witnesses


def signed():
    # Apply the affine-span premise on the originals under both signs.
    from random import Random

    from testing_all_quadratic_consequences_at_the_wrong_power_address import (
        CORE,
        encode,
        old,
    )

    C = Cube(6, 3)
    closed = C.close(C.clause(c) for c in CORE)
    assert len(closed) == 20 and min(closed) >= C.start[3]
    for seed in (37, 38):
        G, _, V, M, rows = encode(seed, True)
        perm, clauses = old.late.rename(66, rows, Random(seed))
        assert old.check(clauses, perm, V, M, G) == 20
        # Directions, not the full assignments, pass unchanged through
        # the signing. An affine consequence hence vanishes on their span.
        U = [
            sum(1 << (abs(perm[i]) - 1) for i, m in enumerate(M) if m >> k & 1)
            for k in range(6)
        ]
        assert rank(U) == 6
        # Take the first six basis vectors as these six and all
        # remaining directions as a complement. The omitted space
        # lives inside this six-space.
        assert bounds(6, omitted(6, True)) == (12, 1)
        print("signed", seed, len(clauses), [v.bit_count() for v in U], "proposals", 32)


def mixed():
    from pricing_a_genuine_address_by_public_quadratic_derivatives import (
        budget,
        concealed,
    )

    fs, _, _, _ = concealed(3, 2, 2, 1913)
    assert len(budget(fs)[3]) == 8
    ranks = []
    for mask in range(1, 1 << len(fs)):
        rows = [0] * 12
        for j in ones(mask):
            for i, x in enumerate(fs[j].rows):
                for k in ones(x):
                    rows[i] ^= 1 << k
                    rows[k] ^= 1 << i
        ranks.append(rank(rows))
    assert min(ranks) == 4
    print("mixed product", len(ranks), min(ranks), "no star, residual rank", 8)


def main():
    signed()
    mixed()
    for n in (6, 7, 8, 11, 13):
        for cut in (True, False):
            B = omitted(n, cut)
            check_ranks(n, B)
            b = len(B)
            u, w = bounds(n, B)
            if cut:
                assert w < n - 1
            else:
                assert u == (n - 2) ** 2 and w == n
            print(
                "directions", n, "omitted", b, "shadow", u, "possible image at most", w
            )
    for d in (3, 4):
        for t in (3, 4):
            print("clique test", t, d, pc_pressure(t, d))


if __name__ == "__main__":
    main()
