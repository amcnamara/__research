"""A connected failure of the two compiled strategies. Only projections
are needed to locate the first bad prohibition. This is not a materialized
reader run. The clauses themselves also give a direct bypass.
"""

from itertools import combinations, product
from math import comb

from merging_compatible_residuals_during_the_signed_history import label_check, model
from solving_unknown_binary_remainders_with_one_bit_per_reply import (
    Program,
    pack,
    rank,
    reaches,
    satisfies,
)


def body(r):
    C = []
    for i in range(1, r + 1):
        x, z, y, u = i, r + i, 2 * r + i, 3 * r + i
        Y = -y if i == 2 else y
        # Every quartet forces its own y polarity. All graph edges
        # here arise from triples with three different indices.
        C.extend([(s * z, Y, t * u) for s, t in product([-1, 1], repeat=2)])
        C.extend([(s * x, -s * y, b * z) for s, b in product([-1, 1], repeat=2)])
    C.extend(combinations(range(r + 1, 2 * r + 1), 3))
    return 4 * r, C


def unresolved():
    # On a quartet outside the k selected groups, the first and last
    # remaining indices are z,u. For equality they are x,y.
    P = Program(7)
    x, z, y, u = 1, 2, 3, 4
    block = [(s * z, y, t * u) for s, t in product([-1, 1], repeat=2)]
    block.extend((s * x, -s * y, b * z) for s, b in product([-1, 1], repeat=2))
    pairs = []
    for row in block:
        bits = [1 if a in row else -1 for i in range(1, 5) for a in (-i, i)]
        pairs.append((rank(P, bits, 1)[0], rank(P, bits[::-1], 1)[0][::-1]))
    # Edges entirely on other positions cannot reach x or y.
    outcome = reaches(P, pairs, 4)
    assert not P.gates and outcome[0] == outcome[2] == -1
    assert not satisfies(block, [int(v > 0) for v in outcome])


def earlier(r, n, C):
    # Check the actual reduced clause images for both values of each
    # observed x. Each marked pair is a private certificate of the bit.
    priv = set()
    for i in range(1, r + 1):
        for v in (-1, 1):
            needed = frozenset((v * (2 * r + i), r + i))
            M = [c for c in C if all(abs(j) > r for j in c)]
            for a in (-1, 1):
                small = [{j for j in c if abs(j) > r} for c in C if -a * i in c]
                assert any(row <= needed for row in small) == (v == a)
            assert not any(set(c) <= needed for c in M)
            # No other group produces a subset of this two-literal set.
            for c in C:
                if all(abs(j) != i for j in c):
                    assert not {j for j in c if abs(j) > r} <= needed
            priv.add(needed)
    assert len(priv) == 2 * r and n == 4 * r


def connected(r):
    n, C = body(r)
    assert len(C) == len(set(C)) == 8 * r + comb(r, 3)
    assert all(len({abs(x) for x in c}) == 3 for c in C)
    t = 36 * r + 4 * comb(r, 3) + 3
    k = t.bit_length() - 1
    assert r >= k + 2 and r >= 12
    earlier(r, n, C)
    H, F = pack(n, C)
    assert H == 512 * t * t
    chosen = [int(i != 1) for i in range(r)]
    sol = chosen + [1] * r + chosen + [0] * r
    assert satisfies(C, sol)
    if r <= 16:
        assert satisfies(F, label_check(n, C, sol))
    # Direct synchronous projection of the retained list. All different
    # patterns are incomparable until the first r positions have left.
    assert 2 ** (k + 1) > t
    assert not any(j >> (k + 1) for j in range(t))
    best = (3 << (k - 1)) - 1
    first_omission = k + 1 if best >= t else k + 2
    assert int("10" + "1" * (first_omission - 2), 2) >= t
    # Complement on the second x means no increasing path with zero labels.
    assert chosen[:2] == [1, 0]
    print(
        "coupled",
        r,
        t,
        H,
        k,
        2**r,
        first_omission,
        "first loss after 2G+2 at",
        1,
        t * t + t + 1,
        flush=True,
    )


def small():
    # Small direct behavior with an independent artificial cap.
    # The full claim instead uses cap=t and r>=12.
    for r in range(3, 8):
        n, C = body(r)
        size = 2**r
        w, tr = model(n, C, size)
        assert tr[:r] == [2**i for i in range(1, r + 1)]
        assert w and w[:2] == [1, 0] and satisfies(C, w)
        z, loss = model(n, C, size // 2)
        assert z is None and loss[r - 1] == size
        print("direct", r, tr[:r], loss[-1], flush=True)


if __name__ == "__main__":
    unresolved()
    small()
    for r in (12, 13, 16, 20, 25, 32):
        connected(r)
