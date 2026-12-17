"""Use one physical law for every completion of the saved old prefix.

The reduced test uses a deterministically enumerated subfamily of nonsingular
alternating masks, then a fixed random sample on all edges. No full-rank assumption on the erased bits is used here.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from random import Random
from unittest.mock import patch

from adding_three_crossing_sums_to_the_signed_root_question import (
    flip,
    incidence,
    key,
    late,
    old,
    parity,
    read,
    scan,
)


def rank(rows):
    piv = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in piv:
                piv[j] = row
                break
            row ^= piv[j]
    return len(piv)


def tilt(v, n, j, r):
    return (r - n + 2 * v.bit_count()) ** (2 * j)


def check_coefficients(n=5):
    # For each set of shared signs, the second tuple equals the first
    # there up to a prescribed vector. Other signs are fresh.
    N = 1 << n
    tests = 0
    for j in [1, 2, 4, 6]:
        r = isqrt(j * n - 1) + 1
        raw = [tilt(v, n, j, r) for v in range(N)]
        total = sum(raw)
        hat = [
            sum(w * (1 - 2 * parity(v & t)) for v, w in enumerate(raw))
            for t in range(N)
        ]
        assert hat[0] == total
        for t, co in enumerate(hat):
            assert abs(co) * r ** t.bit_count() <= total * (2 * j) ** t.bit_count()
        for bit in (0, *[1 << i for i in range(n)]):
            for both in range(N):
                vals = Counter()
                for v, w in enumerate(raw):
                    vals[v & both] += w * (1 - 2 * parity(v & bit))
                support = [s for s in range(N) if s & both == s]
                for shift in support:
                    direct = sum(vals[v] * vals[v ^ shift] for v in support) * len(
                        support
                    )
                    sumco = sum(
                        hat[t ^ bit] ** 2 * (1 - 2 * parity(t & shift)) for t in support
                    )
                    assert direct == sumco
                    tests += 1
    print("joint conditional sums", tests, flush=True)


def small_alternating():
    D = 4
    pairs = list(combinations(range(D), 2))

    def apply(a, x):
        y = 0
        for i in key.bits(a):
            u, v = pairs[i]
            y ^= ((x >> u) & 1) << v
            y ^= ((x >> v) & 1) << u
        return y

    valid = [
        a for a in range(1 << len(pairs)) if all(apply(a, y) for y in range(1, 16))
    ]
    mult = Counter()
    for a in valid:
        for b in valid:
            h = sum(apply(a ^ b, x) == 0 for x in range(1, 16))
            mult[h] += 1
    for x in range(1, 16):
        result = Counter(apply(a, x) for a in valid)
        assert set(result) == {y for y in range(1, 16) if not parity(x & y)}
        assert set(result.values()) == {4}
    assert sum(c * s for s, c in mult.items()) * 7 == 15 * len(valid) ** 2
    print("alternating", len(valid), mult)


def responses(loops, edges, diff):
    # A has off-diagonal blocks D,D^T, with D ranging over GL_4.
    cross = [diff[edges[tuple(sorted((u, v)))]] for u in loops[:4] for v in loops[4:]]
    assert len(set(cross)) == 16
    signs = Counter()
    for i in range(1 << 16):
        if rank([i >> (4 * j) & 15 for j in range(4)]) != 4:
            continue
        change = 0
        for t in key.bits(i):
            change ^= cross[t]
        signs[change] += 1
    assert sum(signs.values()) == 15 * 14 * 12 * 8
    return signs


def sample(loops, edges, diff, count=8192):
    rng = Random(2077)
    pairs = list(combinations(range(8), 2))
    points = Counter()
    tries = 0
    got = 0
    while got < count:
        tries += 1
        mask = rng.getrandbits(28)
        matrix = [0] * 8
        change = 0
        for i in key.bits(mask):
            a, b = pairs[i]
            matrix[a] ^= 1 << b
            matrix[b] ^= 1 << a
            change ^= diff[edges[tuple(sorted((loops[a], loops[b])))]]
        if rank(matrix) == 8:
            points[change] += 1
            got += 1
    print("all edges", rank(points), len(points), "trials", tries, flush=True)
    return points


def test_bank(B, names, signs, missing, j):
    size = 1 << missing
    R = isqrt(j * size - 1) + 1
    changes = [key.key(y << (len(names) - missing), B) for y in range(size)]
    freq = Counter(changes)
    covered = set()
    outcomes = Counter()
    deferred = Counter()
    matched = []
    for choice in range(32):
        if choice in covered:
            continue
        targets = {k ^ choice for k in freq}
        covered.update(targets)
        codes = sum(1 << k for k in targets)
        accept = {}
        for a, mult in signs.items():
            total = size - 2 * ((a & codes).bit_count() * (size // len(targets)))
            accept[a] = (R - total) ** (2 * j) * mult
        denom = sum(accept.values())
        slots = 1 << (denom - 1).bit_length()
        means = [
            sum((1 - 2 * ((a >> k) & 1)) * t for a, t in accept.items())
            for k in range(32)
        ]
        real = [F(1, 2) - F(means[i], 2 * slots) for i in targets]
        proposed = F(1, 2) - F(sum(means), 64 * slots)
        for t in real:
            outcomes[t > F(1, 2), t > proposed] += 1
            deferred[t] += 1
        matched.extend(u - proposed for u in real)
    assert len(covered) == len(matched) == 32
    avg = sum(matched) / 32
    print(
        "missing",
        missing,
        "distinct",
        len(freq),
        "order",
        j,
        "range",
        float(min(deferred)),
        float(max(deferred)),
        "gap",
        float(avg),
        "wins",
        outcomes,
        flush=True,
    )
    if len(freq) == 32:
        assert not avg
    return len(freq), min(deferred), max(deferred), min(matched), avg


def check_public(n, rows):
    names, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    edges = scan(rows, loops, diff)
    assert len(names) == 37 and len(B) == 5 and len(loops) == 8
    packed = key.right_inverse(names, B)
    base = old.restore(clauses)
    for j in range(32):
        x = sum((packed[t] >> j & 1) << i for i, t in enumerate(names))
        assert key.key(x, B) == j
        assert old.restore(flip(clauses, base ^ x)) == x
    signs = responses(loops, edges, diff)
    print("rank", rank(signs), "profiles", len(signs), "joint", sum(signs.values()))
    subset = test_bank(B, names, signs, 3, 1)
    assert subset == (
        4,
        F(3997, 16384),
        F(12445, 16384),
        F(-16921, 65536),
        F(161721, 1048576),
    )
    signs = sample(loops, edges, diff)
    for t in [2, 3, 4, 5, 6]:
        test = test_bank(B, names, signs, t, 1)
        print("exact", 1, t, *test, flush=True)
        assert test[0] == 1 << (t - 1) and test[1] > F(1, 2)
        if t < 6:
            assert test[3] > 0
        if t == 5:
            assert test[1:] == (
                F(152479, 262144),
                F(39681, 65536),
                F(157717, 4194304),
                F(47967, 1048576),
            )
        if t == 6:
            assert test[3] == F(-4011, 262144) and not test[4]
    return names, base, diff, key.key(base, B)


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        circuit, w = late.circuit(400, source=lambda: data)
    n, rows = circuit.full()
    words = circuit.pair(w)
    del circuit
    perm, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    names, x, diff, k = check_public(n, R)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(R, a, b)
    assert sum(((a >> (i - 1)) & 1) << j for j, i in enumerate(names)) == x
    assert a ^ b == sum(1 << (i - 1) for i, d in diff.items() if d >> k & 1)


if __name__ == "__main__":
    import sys

    check_coefficients()
    small_alternating()
    if "--signed" in sys.argv:
        signed()
