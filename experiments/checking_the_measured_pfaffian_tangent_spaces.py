"""Finite rank checks, separate from the sampler. Work in binary arithmetic.

The determinant tables and all their dual derivatives are computed by
direct expansion. This script is independent of the inverse pairings.
"""

from collections import Counter

from reading_measured_bits_from_pfaffian_tangents import (
    CYCLE4,
    H4,
    TREE,
    TREE4,
    basis,
    bit,
    cycle,
    ingredients,
    natural,
)
from testing_a_signed_determinant_at_the_true_address import force


def allrows(H, forest, successors, individual=False):
    Y, marks = ingredients(H, successors)
    if individual:
        marks = list(range(len(Y)))
    m, q = 2 * len(Y), len(marks)
    # Write each row as blocks of m bits. The first is nominal.
    # Tangent blocks multiply to zero in any product.
    for j, i in enumerate(marks):
        a, b, c, d = Y[i]
        Y[i] = (a, b, c, d ^ (d << (m * (j + 1))))
    mask = (1 << m) - 1
    step = sum(1 << (m * j) for j in range(q + 1))
    tangent = step - 1

    def red(x, K):
        for h, v in K.items():
            c = (x >> h) & step
            if c:
                if c & 1:
                    x ^= v
                x ^= (v & mask) * (c & ~1)
        return x

    def augment(x, K, t, defect):
        y = red(x, K)
        w = y & mask
        # One nominally dependent pivot can contribute a first derivative.
        if w == 0:
            if y == 0 or defect:
                return 0, 0
            return t, y
        h = (w & -w).bit_length() - 1
        z = (y >> h) & tangent
        K[h] = y ^ (z * w)
        return t ^ z, defect

    K = {}
    t = 1
    d = 0
    for i in forest:
        a, b, c, g = Y[i]
        t, d = augment(a ^ g, K, t, d)
        t, d = augment(b ^ c, K, t, d)
        assert t and not d
    pairs = []
    for i, (a, b, c, g) in enumerate(Y):
        if i in forest:
            continue
        pairs.extend([(a, b), (c, g)])
    k = len(pairs) // 2
    co = Counter()
    stat = Counter()

    def rec(start, r, K, t, defect, label):
        stat["nodes"] += 1
        if not r:
            if defect:
                T = red(defect, K)
                h = next(j for j in range(m) if j not in K)
                t = (T >> h) & tangent
            if t:
                stat["terms"] += 1
                co[label] ^= t
            return
        for h in range(start, len(pairs) - r + 1):
            a, b = pairs[h]
            L = K.copy()
            u, y = augment(a, L, t, defect)
            if not u:
                continue
            v, z = augment(b, L, u, y)
            if v:
                rec(h + 1, r - 1, L, v, z, label + (1 << (2 * (h // 2))))

    rec(0, k, K, t, d, 0)
    return (
        {
            r: sum(((v >> (m * j)) & 1) << j for j in range(q + 1))
            for r, v in co.items()
            if v
        },
        k,
        stat,
    )


def minor_table(H, S, cyc):
    Y, _ = ingredients(H, cyc)
    m = 2 * len(Y)
    mask = (1 << m) - 1

    def red(x, K):
        for h, v in K.items():
            if x >> h & 1:
                x ^= v
        return x

    def aug(x, K):
        y = red(x, K)
        if not y:
            return False
        K[(y & -y).bit_length() - 1] = y
        return True

    B = {}
    for i in S:
        a, b, c, d = Y[i]
        assert aug((a ^ d) & mask, B) and aug(b ^ c, B)
    pairs = []
    indices = [i for i in range(m) if i not in B]

    def conv(x):
        y = red(x & mask, B)
        return sum(((y >> j) & 1) << i for i, j in enumerate(indices))

    for i, (a, b, c, d) in enumerate(Y):
        if i not in S:
            pairs.extend([(conv(a), conv(b)), (conv(c), conv(d))])
    k = len(pairs) // 2
    C = Counter()

    def rec(start, r, K, label):
        if not r:
            # The remaining plane gives all two-row extensions at once.
            h, i = [j for j in range(2 * k) if j not in K]
            a, b = 1 << h, 1 << i
            for j, x in reversed(list(K.items())):
                a |= ((a & x).bit_count() & 1) << j
                b |= ((b & x).bit_count() & 1) << j
            item = 0
            for j in range(1, 2 * k):
                t = (a if b >> j & 1 else 0) ^ (b if a >> j & 1 else 0)
                item |= (t & ((1 << j) - 1)) << (j * (j - 1) // 2)
            C[label] ^= item
            return
        for h in range(start, len(pairs) - r + 1):
            a, b = pairs[h]
            L = K.copy()
            if aug(a, L) and aug(b, L):
                rec(h + 1, r - 1, L, label + (1 << (2 * (h // 2))))

    rec(0, k - 1, {}, 0)
    return {k: v for k, v in C.items() if v}, pairs


def subspaces(pairs, k, local):
    h = 2 * k
    groups = []
    for i in range(k):
        R = {}
        low = [x for y in pairs[2 * i : 2 * i + 2] for x in y]
        right = low if local else [1 << j for j in range(h)]
        for a in low:
            for b in right:
                v = 0
                for j in range(1, h):
                    t = (a if b >> j & 1 else 0) ^ (b if a >> j & 1 else 0)
                    v |= (t & ((1 << j) - 1)) << (j * (j - 1) // 2)
                basis(R, v)
        groups.append(list(R.values()))
    return groups


def dimensions(U, pairs, co, q, mode, split=False):
    k = len(pairs) // 2
    groups = subspaces(pairs, k, mode == "local")
    offset = 0
    W = Counter()
    for i, b in enumerate(groups):
        for a, v in U.items():
            if a >> (2 * i) & 3 == 2:
                # Discard degree three for full ambient forms only.
                if mode != "full":
                    assert not any((y & v).bit_count() % 2 for y in b)
                continue
            u = (
                v
                if mode == "full"
                else sum(((y & v).bit_count() & 1) << j for j, y in enumerate(b))
            )
            if u:
                W[a + (1 << (2 * i))] ^= u << offset
        offset += k * (2 * k - 1) if mode == "full" else len(b)
    R = {}
    for a in set(W) | set(co):
        X = co.get(a, 0)
        v = W.get(a, 0)
        for i in range(k):
            h = (a >> (2 * i)) & 3
            if h != 1:
                j = i if not split else 2 * i + h // 2
                X |= v << (q + offset * j)
        basis(R, X)
    return info(R, q)


def info(R, q):
    # Eliminate every column except the left q (nominal + marked).
    return len(R), sorted(R[h] for h in R if h < q)


def lie(H, S, C):
    # The larger label test on nominal and all single weight derivatives.
    co, k, _ = allrows(H, S, C, True)
    q = 1 + 3 * len(H)
    T = Counter()
    for a, v in co.items():
        T[a] ^= v & 15
        for i in range(k):
            x = (a >> (2 * i)) & 3
            if x != 1:
                T[a] ^= v << ((i + 1) * q)
            else:
                for j in range(k):
                    if i == j:
                        continue
                    a2 = a - (1 << (2 * i)) + (1 << (2 * j))
                    T[a2] ^= v << (q * (1 + k + i * k + j))
    R = {}
    for v in T.values():
        basis(R, v)
    assert info(R, 4)[0] == 1945 and len(info(R, 4)[1]) == 4
    print("label derivatives", info(R, 4), flush=True)


def check(H, S, C, old, expected):
    co, k, stat = allrows(H, S, C)
    q = 1 + len({abs(a) for row in H for a in row})
    U, pairs = minor_table(H, S, C)
    assert co[sum(1 << (2 * j) for j in range(k))] == 2 * old + 1
    print(
        "sites",
        k,
        "nonzero determinants",
        stat["terms"],
        "cofactors",
        len(U),
        flush=True,
    )
    for key, goal in expected.items():
        data = dimensions(U, pairs, co, q, key, key == "split")
        print(key, data, flush=True)
        assert data[0] == goal[0] and (
            data[1] == goal[1] if goal[1] else len(data[1]) == q
        )


def test():
    for old in (1, 2):
        H = force((1, 2, 3), old)
        lie(H, TREE, cycle)
        check(
            H,
            TREE,
            cycle,
            old,
            {
                "local": (458 if old == 1 else 444, None),
                "tangent": (3386 if old == 1 else 3398, [2 * old + 1]),
                "full": (14438 if old == 1 else 14306, [2 * old + 1]),
            },
        )
    violations = [
        {i for i, row in enumerate(H4) if not any(bit(w, b) for b in row)}
        for w in range(16)
    ]
    assert [i for i, V in enumerate(violations) if not V] == [3]
    assert all({i} in violations for i in range(8))
    tree, successors = natural(H4)
    # Occurrence 7 of the formula carries name three and is outside both
    # trees, leaving its successor wire available for the connector.
    assert abs(H4[7 // 3][7 % 3]) == 3 and 7 not in set(tree) | set(TREE4)
    check(H4, tree, successors, 3, {"tangent": (5161, [7])})
    check(H4, tree, CYCLE4, 3, {"tangent": (5287, [7])})
    check(H4, TREE4, successors, 3, {"tangent": (5251, [7])})
    check(
        H4,
        TREE4,
        CYCLE4,
        3,
        {"tangent": (5376, [7, 16]), "split": (7374, [7]), "full": (26755, [7])},
    )


if __name__ == "__main__":
    test()
