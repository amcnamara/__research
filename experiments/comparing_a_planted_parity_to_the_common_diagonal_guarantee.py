"""Check the two different objectives through signed clauses, at reduced sizes.

The circuit test has four hits of types 1,1,2,3. This checks the physical
comparison only. It is too short for the all-even argument. Check that
conditioning separately by exact integer sums at six hits.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random
from unittest.mock import patch

import checking_eight_equal_gains_on_the_signed_public_diagonal as old
from prolonging_the_public_odd_power_addresses import multiple

# High tags are the two most significant bits. Low locations are fixed
# by affine rows on the same small table (the reduced test has L=1).
H = [[42, 106, 0], [107, 57, 0], [25, 0, 102], [60, 39, 39]]


def solve_diagonal(n, rows):
    table = old.read(n, rows, power=4)
    assert not table.unsafe and table.calls == 32
    cells, V = old.quotient(table, 256)
    law = old.calibrated(cells, V, 2)
    assert law and law.energy == Fraction(4358752, 6890625)
    assert len(V) == 8 and all(x.bit_count() == 4 for x in V)
    assert all((x ^ y) not in V for x in V for y in V)

    # Compare the 256 possible masks, keeping joint rows intact.
    def votes(m):
        return sum(old.parity(m & v) << i for i, v in enumerate(V))

    masks = {votes(i): i for i in range(256)}
    assert len(masks) == 128
    (odd,) = [i for i in range(1, 256) if all(not old.parity(i & v) for v in masks)]
    assert odd.bit_count() == 5
    # Every mixture misses at least one of these five on average,
    # and uniform over the five separate misses attains this bound.
    cols = [255 ^ (1 << i) for i in range(8) if odd >> i & 1]
    assert all(c in masks for c in cols)
    assert max(i.bit_count() for i in masks) == 7
    return table.loops, [masks[c] for c in cols]


def actual():
    raw = [old.high(H, x) for x in old.X]
    for t, s in zip((1, 1, 2, 3), zip(*raw)):
        assert all(j // 2 in (0, t) for j in s)
    assert [old.parity(old.chord(indices) & 3) for indices in raw] == [0, 0] + [1] * 6
    with patch.object(old, "H", H):
        F, _ = old.circuit(400, source=lambda: old.make_source(0, 506))
    original = old.make_source(0, 506)[0]
    n, C = F.full()
    assert C[: len(original)] == original
    assert sum(set(map(abs, row)) == {1, 4, 256} for row in original) == 4
    perm, rows = old.rename(n, C, Random(847))
    print("physical", n, len(C), flush=True)
    loops, menu = solve_diagonal(n, rows)
    # Use the old formula only to verify, no private chart in the menu.
    units = {abs(perm[j]) for j in range(36, 40)}
    index = {
        frozenset(row): number
        for number, row in enumerate(rows)
        if any(abs(v) in units for v in row)
        and all(abs(v) in units or abs(v) in (abs(perm[1]), abs(perm[2])) for v in row)
    }
    assert len(index) == 16
    votes = []
    peaks = []

    def literal(word, v):
        return ((word >> (abs(v) - 1)) & 1) ^ (v < 0)

    def fails(word):
        return 1 - literal(word, perm[256])

    def event(word, j):
        return literal(word, perm[F.tags[j, j]])

    def corrected(word, j):
        return event(word, 0) ^ event(word, 1) ^ (fails(word) & event(word, j))

    roots = set()
    columns = []
    checks = []
    for i in range(8):
        source, true, key, _ = old.make_source(i, 506)
        roots.add(key % 8)
        switches = set()
        assert len(original) == len(source)
        for a, b in zip(original, source, strict=True):
            for v, w in zip(a, b, strict=True):
                assert abs(v) == abs(w)
                if v != w:
                    switches.add(abs(v))
        assert len(switches) == i.bit_count()
        assert all(
            list(a) == [(-x if abs(x) in switches else x) for x in b]
            for a, b in zip(source, original)
            if tuple(a) != tuple(b)
        )
        ids = {abs(perm[j]) for j in switches}

        def update(row, ids=ids):
            return tuple(-v if abs(v) in ids else v for v in row)

        # Flip only the 4 original units and their padding.
        aa, bb = (old.relabel(v, perm) for v in F.pair(true))
        rr = [(a, b) for a, b in zip(original, source) if tuple(a) != tuple(b)]
        diff = {frozenset(perm[j] if j > 0 else -perm[-j] for j in a) for a, b in rr}
        assert len(diff) == 4 * len(ids)
        changed = rows.copy()
        for z in diff:
            u = index[z]
            changed[u] = update(changed[u])
        assert old.satisfied(changed, aa, bb)
        del changed
        assert fails(aa) == fails(bb) == (key % 8 < 2)
        peaks.append([corrected(aa, j) ^ corrected(bb, j) for j in range(8)])
        votes.append(sum(peaks[-1]))
        v = old.packed(aa ^ bb, loops)
        hit = sum(old.parity(v & m) for m in menu)
        checks.append(hit)
        columns.append(aa ^ bb)
    assert sorted(votes) == [4] * 2 + [8] * 6 and all(r[0] for r in peaks)
    print("gated signed trials", votes, "site zero perfect", flush=True)
    assert len(roots) == 8 and sorted(checks) == [4] * 5 + [5] * 3
    assert all(
        sum(old.parity(old.packed(v, loops) & m) for v in columns) == 7 for m in menu
    )
    # Scope check. The eight old instances choose particular suffixes.
    # Compare also on off-diagonal cells. No prediction of the true
    # key using those cells is assumed in solve_diagonal.
    code = {0: []}
    for j in F.tags.values():
        pos = abs(perm[j])
        image = sum(((v >> (pos - 1)) & 1) << i for i, v in enumerate(columns))
        code.update({w ^ image: mask + [pos] for w, mask in code.items()})
    print(
        "root votes",
        checks,
        "diagonal 7/8 vs 4/5",
        "array span",
        len(code),
        "perfect",
        255 in code,
    )
    assert 255 in code and len(code) == 256
    assert all(old.parity(v & sum(1 << (j - 1) for j in code[255])) for v in columns)


def traces():
    for k, mod in [(2, 19), (3, 67), (4, 283), (6, 0x1053)]:
        for a in range(1, k + 1):
            if k % a:
                continue
            b = 2 * k
            total = 0
            for z in range(1 << b):
                p = z
                for _ in range(a):
                    p = multiple(p, p, mod)
                t = multiple(z, p, mod)
                f = 0
                for _ in range(b):
                    f ^= t
                    t = multiple(t, t, mod)
                assert f in (0, 1)
                total += 1 - 2 * f
            assert abs(total) == 1 << (k + a)
            print("trace", k, a, total, flush=True)


def condition():
    types = [1, 1, 2, 2, 3, 3]
    cells = [[0, 1, 2 * t, 2 * t + 1] for t in types]
    all_hits = Counter()
    good_hits = Counter()
    for hits in product(*cells):
        v = old.chord(hits)
        all_hits[v] += 1
        if v.bit_count() == 6:
            good_hits[v] += 1
    assert sum(all_hits.values()) == 4096 and sum(good_hits.values()) == 320

    def f(a, v):
        return 1 - 2 * old.parity(a & v)

    def count(tab, a):
        return sum(n * f(a, v) for v, n in tab.items())

    for a in range(256):
        ideal = 1
        for c in cells:
            ideal *= sum(f(a, 1 << j) for j in c)
        assert count(all_hits, a) == ideal
        for p in [0, 1]:
            for tab in [all_hits, good_hits]:
                direct = 2 * sum(
                    n * f(a, v) for v, n in tab.items() if old.parity(v & 3) == p
                )
                assert direct == count(tab, a) + (1 - 2 * p) * count(tab, 3 ^ a)
    print(
        "retained by planted parity",
        [
            sum(n for v, n in good_hits.items() if old.parity(v & 3) == p)
            for p in [0, 1]
        ],
        flush=True,
    )


if __name__ == "__main__":
    traces()
    condition()
    actual()
