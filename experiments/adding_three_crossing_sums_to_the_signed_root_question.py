"""Draw the same packet masks before the true and the substituted trials.

All arithmetic is exact. The old sign changes are limited to old clauses.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from sharing_one_old_parity_across_the_actual_star_changes import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    parity,
    read,
    scan,
)


def join(i, j):
    # Each encoded pair is (old sum, toggle parity).
    v, a = i
    w, b = j
    return a * b ^ a * w ^ v * b


def local():
    counts = Counter()
    for vals in product(range(4), repeat=3):
        bits = [divmod(i, 2) for i in vals]
        a, b, c = (join(bits[i], bits[(i + 1) % 3]) for i in range(3))
        h = sum(t for _, t in bits)
        counts[h, a ^ b ^ c] += 1
        if h == 3:
            assert a ^ b ^ c == 1
        if h == 0:
            assert a ^ b ^ c == 0
    for number in [2, 3, 5, 8]:
        arcs = set()
        for a, b in product(range(number), repeat=2):
            c = (a + b) % number
            points = (a, b + number, c + 2 * number)
            for e in combinations(points, 2):
                assert e not in arcs
                arcs.add(e)
        assert len(arcs) == 3 * number**2
    print("three bins", counts, flush=True)


def density(V):
    # 2^12 equally likely slots. Unused slots get a fair parity.
    answers = {}
    for u in range(8):
        for sign in range(2):
            wanted = [1 - 2 * (parity(u & i) ^ sign) for i in range(8)]
            total = 0
            cols = [0] * 8
            for m in range(256):
                signs = [1 - 2 * parity(m & v) for v in V]
                w = (2 - sum(x * y for x, y in zip(signs, wanted))) ** 2
                total += w
                for i, t in enumerate(signs):
                    cols[i] += t * w
            assert total == 3072 and cols == [-1024 * y for y in wanted]
            answers[u, sign] = cols
    return answers


def check_public(n, rows):
    names, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    edges = scan(rows, loops, diff)
    values = [
        sum(((diff[t] >> j) & 1) << i for i, t in enumerate(loops)) for j in range(32)
    ]
    queries, index, V = groups(values, B)
    assert len(loops) == 8 and len(names) == 37 and len(B) == 5
    assert len(set(V)) == 8 and all(x.bit_count() == 4 for x in V)
    assert all(a ^ b not in V for a, b in combinations(V, 2))
    bank = density(V)
    original = old.restore(clauses)
    packed = key.right_inverse(names, B)
    # Each legal flip restores one different word by solving the odd equations.
    stores = []
    for j in range(32):
        x = sum((packed[t] >> j & 1) << i for i, t in enumerate(names))
        adjusted = flip(clauses, x ^ original)
        assert key.key(x, B) == j and all(
            any(old.early.bit(x, l) for l in c) for c in adjusted
        )
        stores.append(old.restore(adjusted))
        assert stores[-1] == x
    sums = [[0] * 32 for _ in stores]
    hostile = [[0] * 32 for _ in stores]
    maximum = 0
    active = Counter()
    for group in combinations(loops, 3):
        tri = [edges[p] for p in combinations(sorted(group), 2)]
        # Four packets, one per loop and one for the three crossing sums.
        packet = [*group, *tri]
        assert len(set(packet)) == 6
        hits = []
        for k in range(32):
            v = [diff[t] >> k & 1 for t in packet]
            h = sum(v[:3])
            crossed = sum(v[3:]) % 2
            assert h != 3 or crossed
            active[h, crossed] += 1
            hits.append(sum(b << i for i, b in enumerate(v[:3] + [crossed])))
        for u in range(8):
            q = 0
            for i in key.bits(u):
                q ^= queries[i]
            p = 0
            for i in key.bits(q):
                p ^= B[i]
            cells = list(key.bits(p))
            split = [sum(1 << j for j in cells[k::4]) for k in range(4)]
            maximum = max(maximum, max(r.bit_count() for r in split))
            for real, store in enumerate(stores):
                localbits = sum(parity(r & store) << j for j, r in enumerate(split))
                assert parity(localbits) == parity(index[real] & u)
                for coin in range(16):
                    table = bank[u, parity(coin)]
                    unswitched = bank[u, 0]
                    for k, t in enumerate(hits):
                        out = 1 - 2 * parity((coin ^ localbits) & t)
                        sums[real][k] += out * table[index[k]]
                        hostile[real][k] += out * unswitched[index[k]]
    # Independent fair tape lengths are six bits choosing a triple (eight
    # failures), three for the question, four pads, twelve for the square.
    unit = 1 << 25
    assert maximum == 7
    assert sum(active.values()) == 56 * 32
    result = Counter()
    wrong = Counter()
    for r in range(32):
        for k in range(32):
            assert sums[r][k] == (-unit // 64 if index[r] == index[k] else 0)
        for raw, target in [(sums, result), (hostile, wrong)]:
            real = F(1, 2) - F(raw[r][r], 2 * unit)
            fake = F(1, 2) - F(sum(raw[r]), 64 * unit)
            target[real, fake] += 1
    print(
        "triangle hits",
        active,
        "probe cap",
        maximum,
        "real and fake",
        result,
        "without the global sign",
        wrong,
        flush=True,
    )
    assert result == Counter({(F(65, 128), F(513, 1024)): 32})
    assert sum(a * b for (a, _), b in wrong.items()) == sum(
        a * b for (_, a), b in wrong.items()
    )
    return names, original, diff, key.key(original, B)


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

    local()
    if "--signed" in sys.argv:
        signed()
