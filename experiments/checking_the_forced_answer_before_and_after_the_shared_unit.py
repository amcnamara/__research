"""Direct CRT joins for one live marker and exact bounds after conditioning."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb

from a_single_live_row_for_two_opposite_demand_bodies import Joined, miniature
from one_common_pair_of_checks_for_all_affine_marker_queries import Queries


def original(h, e, b):
    # Before subtraction. Compile no host and read neither prime separately.
    r = 1 - h
    return {
        (x, y, z)
        for x, y, z in product(range(1, 15), repeat=3)
        if (x + y - b + r) % 3 == 0
        and (x + y - b + r - 1) % 5 == 0
        and (y - e * z) % 3 == 0
        and (y - 1) % 5 == 0
    }


def crt(a, b):
    return (10 * a + 6 * b) % 15


def residues(F):
    A = [
        [crt(x, y) for x, y in zip(l, r, strict=True)]
        for l, r in zip(F.left[3], F.left[5], strict=True)
    ]
    d = tuple(crt(x, y) for x, y in zip(F.neutral[3], F.neutral[5], strict=True))
    assert len(A) == 4 and all(len(r) == 6 for r in A)
    return A, d


def table(A, offset):
    out = defaultdict(set)
    for w in product(range(1, 15), repeat=3):
        y = tuple(sum(r[offset + i] * x for i, x in enumerate(w)) % 15 for r in A)
        out[y].add(w)
    return out


def fiber(a, b, d):
    return {
        v + w
        for y, V in a.items()
        for w in b.get(tuple((x - z) % 15 for x, z in zip(d, y, strict=True)), ())
        for v in V
    }


def joined():
    for l, r in product(range(2), repeat=2):
        F = Joined(miniature(0, l), miniature(1, r)).host().blank
        A, d = residues(F)
        a, b = table(A, 0), table(A, 3)
        seen = []
        for unit in range(4):
            counts = []
            for beta in range(2):
                rhs = tuple((x + (5 + beta) * (i == unit)) % 15 for i, x in enumerate(d))
                W = fiber(a, b, rhs)
                if unit == 0:
                    assert all(tuple(x % q for x in rhs) == F.right(q, 0, beta) for q in (3, 5))
                    X, Y = original(0, l, beta), original(1, r, beta)
                    assert W == {v + w for v, w in product(X, Y)}
                counts.append(len(W))
            seen.append(tuple(counts))
        assert seen[0] == (140 * r, 140 * l)
        assert seen[2] == ((0, 196) if not r else (140, 196))
        print("enabled", l, r, "live at 0/1/2/3", seen)


def shared(h, s, signal):
    # y = s0*z + t1 + t2 and tj = sj*z. Auxiliary quinary
    # entries are forced nonzero, preserving all original covers.
    return Queries(
        {
            3: ((1, 1, 0, 0, 0), (0, 1, -s[0], -1, -1), (0, 0, -s[1], 1, 0), (0, 0, -s[2], 0, 1)),
            5: ((1, 1, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 0, 1 + signal, 0), (0, 0, 0, 0, 1)),
        },
        {3: (h - 6, 0, 0, 0), 5: (h - 5, 1, 1, 1)},
        1,
        5,
    )


def lifted(F, b):
    opts = []
    for q in [3, 5]:
        V = [v for v in product(range(q), repeat=F.size) if F.valid(v, 0, b, q)]
        assert len(V) == q
        opts.append(V)
    words = {tuple(crt(x, y) for x, y in zip(X, Y, strict=True)) for X, Y in product(*opts)}
    return {w for w in words if 0 not in w}


def threes(e):
    return [(u, v, (e - u - v) % 3) for u, v in product(range(3), repeat=2)]


def saturate():
    for h, e, g in product(range(2), repeat=3):
        for share in threes(e):
            B = shared(h, share, g)
            for beta in (0, 1):
                W = lifted(B, beta)
                assert len(W) == len(original(h, e, beta))
                assert {w[:3] for w in W} == original(h, e, beta)

    # Lists of (left enable, right enable, quinary public signal).
    laws = (
        [(0, 1, 0), (0, 1, 0), (0, 1, 1), (1, 1, 1)],
        [(1, 0, 1), (1, 0, 1), (1, 0, 0), (0, 0, 0)],
    )
    pre = []
    post = []
    for i, law in enumerate(laws):
        rows = []
        for l, r, g in law:
            for s, t in product(threes(l), threes(r)):
                F = Joined(shared(0, s, g), shared(1, t, 0)).host().blank
                left = tuple(F.left[3][j][2] for j in (1, 2, 3))
                right = tuple(F.left[3][j][7] for j in (5, 6, 7))
                label = F.left[5][2][3] - 1
                assert label == g
                # These seven entries determine the whole host.
                A = {
                    (j, k): x
                    for j, v in enumerate(F.left[3])
                    for k, x in enumerate(v)
                    if (j, k) not in [(1, 2), (2, 2), (3, 2), (5, 7), (6, 7), (7, 7)]
                }
                key = (
                    A,
                    F.left[5][:2] + (F.left[5][2][:3] + F.left[5][2][4:],) + F.left[5][3:],
                    F.neutral,
                )
                if not i and not rows:
                    common = key
                assert common == key
                assert ((-sum(left)) % 3, (-sum(right)) % 3) == (l, r)
                assert l == r or l == i
                rows.append((label, left + right, l != r))
        pre.append(rows)
        post.append([x for x in rows if x[2]])

    views = 0
    for i, j in combinations_with_replacement(range(6), 2):

        def view(rows, i=i, j=j):
            return Counter((b, x[i], x[j]) for b, x, _ in rows)

        l, r = map(view, pre)
        assert l == r and len(l) == (6 if i == j else 18)
        l, r = map(view, post)
        assert sum(l.values()) == sum(r.values()) == 243
        assert sum(abs(l[v] - r[v]) for v in l.keys() | r.keys()) == 162
        views += 1
    yes = [sum(z[0] for z in data) for data in pre + post]
    assert yes == [162, 162, 81, 162]
    print("two-entry views", views, "pre/324 then post/243", yes)


def parameters():
    # Bound strictly, avoiding rounded logarithms in the union estimates.
    for q in (3, 5):
        assert q * q >= 2**3
        for step, x, t in [(100, 12, 960), (500, 15, 8192)]:
            assert Fraction(x, t) + Fraction(8, 2**x) + Fraction(1, 2000) < Fraction(3, 2 * step)
    assert (1 << 1) * 64**32 > 65**32
    for a, b, c, s in ((101, 101, 98, 15), (101, 26, 9, 3), (26, 101, 19, 5)):
        k = 11900 * c
        # Stronger residual loss after paying 2^(5N/10000).
        lhs = pow((3**a) * (5**b) * 32, 250) * (s - 1) ** k
        rhs = s**k
        extra = (rhs.bit_length() - lhs.bit_length()) // 250
        if lhs << (250 * extra) >= rhs:
            extra -= 1
        assert (lhs << (250 * extra)) < rhs <= (lhs << (250 * (extra + 1)))
        assert extra >= 9
        print("survival divisor", s, "certified exponent numerator", extra)

    for n in range(4, 1030):
        d = 14 * n + 8 * comb(n, 3)
        D = 256 * d
        m = 4000 * D.bit_length()
        N = D * m
        g = D // 16
        s = m * 99 // 100
        K, r = divmod(3 * N // 400 - (n + 1), s)
        u = (119 * D + 249) // 250
        J = K + 1 + d
        H = D - d - J - 1
        assert H - 2 * K >= u and 128 * d - 1 - K >= u and 127 * d - J - K >= u
        assert m % 500 == 0 and g * m // 125 + N // 500 + K * s + r + n + 1 == N // 100
        assert 64 * J < D and 6400 * (K - d) >= 23 * D
        assert D * 3 <= 400 * K and K * 2500 < 19 * D
        assert min(Fraction((g + 1) * m, 8192), Fraction((K + 1) * m, 960)) > Fraction(
            2 * N, 262144
        )
        assert N % 2048 == 0 and D.bit_length() * 4 < s
        assert 9 * N > 10000 * 64 and N > 1024 * 64
        # Strictly fewer calls than the threshold.
        classical = (K - d + 1) * (N // 2048 + 1) - 1
        if n == 4:
            assert (N, K, r, H, u, classical) == (1351680000, 170, 39595, 22180, 10724, 54780082)
            print(
                "excluded",
                classical,
                classical // 2,
                "support at least",
                min((g + 1) * (m // 8192 + 1), (K + 1) * (m // 960 + 1)),
            )


def scalar():
    # Finite common clock. Track all numerators, including the
    # disagreement arbitrarily placed in either deleted set.
    total = 8
    count = sharp = 0
    for d, f in product(range(total), repeat=2):
        for x, y in product(range(total - d + 1), range(total - f + 1)):
            u = Fraction(x, total - d)
            v = Fraction(y, total - f)
            for z, t in product(range(d + 1), range(f + 1)):
                a = Fraction(abs(x + z - y - t), total)
                bound = min(1, (total * a + max(d, f)) / (total - min(d, f)))
                assert abs(u - v) <= bound
                count += 1
                sharp += int(a == 0 and 0 < bound < 1 and abs(u - v) == bound)
    print("submeasures", count, "tight agreements", sharp)
    assert sharp > 0


if __name__ == "__main__":
    joined()
    saturate()
    scalar()
    parameters()
