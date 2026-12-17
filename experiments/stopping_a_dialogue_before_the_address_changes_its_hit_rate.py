"""An actual private-coin crossing and a separate signed old-equation reader.

In the small dialogue both speakers adapt and can retract an earlier
high likelihood. Crossing is only a proof event. It is not a reply.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import log2
from random import Random
from unittest.mock import patch

from choosing_the_unsaved_old_directions_from_the_public_root import (
    flip,
    incidence,
    key,
    late,
    old,
    parity,
    read,
)


def first(path, levels):
    # Maxima throughout the past, rounded up to integer binary logarithms.
    return next((i for i, v in enumerate(path) if v >= levels), len(path))


def ceil_level(x):
    return next(i for i in range(5) if x <= 2**i)


def turn(z, path):
    # Return integer counts out of eight for reply one. On each side
    # repeat a probe once with a more reliable fresh coin.
    now = len(path)
    if now == 0:
        mask, good = 1, 6
    elif now == 1:
        mask, good = 1 << path[0], 7
    elif now == 2:
        mask, good = 2 << path[1], 7
    elif now == 3:
        mask, good = (1 << path[0]) if path[2] else 4, 8
    elif now == 4:
        mask, good = 1 if path[3] else 8, 8
    else:
        mask, good = (3, 5, 9, 15)[path[2] * 2 + path[4]], 7
    return good if (z & mask).bit_count() % 2 else 8 - good


def tables():
    table = {}
    for t in range(7):
        for p in product(range(2), repeat=t):
            counts = (
                [[1] * 16 for _ in range(2)]
                if not t
                else [r.copy() for r in table[p[:-1]][0]]
            )
            if t:
                row = counts[(t - 1) % 2]
                for i in range(16):
                    n = turn(i, p[:-1])
                    row[i] *= n if p[-1] else 8 - n
            sums = [sum(r) for r in counts]
            mass = F(sums[0] * sums[1], 256 * (8**t))
            assert mass > 0
            fs = [[F(16 * c, s) for c in r] for r, s in zip(counts, sums)]
            assert all(sum(row) == 16 for row in fs)
            levels = [[ceil_level(z) for z in row] for row in fs]
            if t:
                for oldr, new in zip(table[p[:-1]][2], levels):
                    new[:] = map(max, oldr, new)
            table[p] = counts, fs, levels, mass
    return table


def dialogue():
    table = tables()
    T = 4
    visits = Counter()
    null = F()
    charge = F()
    changed = F()
    now = F()
    end = F()
    event = F()
    crossing = F()
    info = 0
    for p in product(range(2), repeat=6):
        row = [table[p[:i]] for i in range(7)]
        # The conditional likelihood of a leaf really factors on every pair.
        for x, y in product(range(16), repeat=2):
            raw = F(1, 256)
            for i, a in enumerate(p):
                count = turn((x, y)[i % 2], p[:i])
                raw *= F(count if a else 8 - count, 8)
            _, (f, g), _, pr = row[-1]
            q = pr / 256
            assert raw == q * f[x] * g[y]
            if raw:
                info += float(raw) * log2(float(raw / q))
            crossing_at = first([a[x] + b[y] for _, _, (a, b), _ in row], T)
            if crossing_at == 7:
                continue
            null += q
            charge += raw
            if not raw:
                continue
            visits[crossing_at] += raw
            d = first(
                [ceil_level(a[x]) + ceil_level(b[y]) for _, (a, b), _, _ in row], T
            )
            changed += raw * (d != crossing_at)
            now += raw * (d < 7)
            end += raw * (ceil_level(f[x]) + ceil_level(g[y]) >= T)
            event += raw * parity(x & y)
    # Integrate each crossing immediately at its parent. No later transcript
    # probabilities enter. The threshold is calculated on the active speaker only.
    for p, (counts, fs, levels, pr) in table.items():
        side = len(p) % 2
        if len(p) == 6:
            continue
        for x, y in product(range(16), repeat=2):
            starts = levels[0][x] + levels[1][y]
            if starts >= T:
                continue
            f, g = fs
            mu = pr * f[x] * g[y] / 256
            z = (x, y)[side]
            for a in [0, 1]:
                next_level = table[p + (a,)][2][side][z]
                rise = next_level - levels[side][z]
                if starts + rise >= T:
                    c = turn(z, p)
                    crossing += mu * F(c if a else 8 - c, 8) * parity(x & y)
    assert event == crossing
    print(
        "dialogue", dict(sorted(visits.items())), null, charge, changed, now, end, info
    )
    print("hit at switch", event, "unconditional product", F(15, 32) * charge)
    assert changed and now > end and charge > now
    assert (null, charge, changed, now, end, event) == (
        F(1703, 16384),
        F(24829, 32768),
        F(1029, 32768),
        F(2975, 4096),
        F(21903, 32768),
        F(94073, 262144),
    )
    assert event != F(15, 32) * charge


def transform(values):
    out = list(values)
    stride = 1
    while stride < len(out):
        for i in range(len(out)):
            if i & stride:
                a, b = out[i - stride], out[i]
                out[i - stride] = a + b
                out[i] = a - b
        stride *= 2
    return out


def masks(diff, loops, toggle):
    # Solve for a parity that hits this entire very short signed list,
    # if one exists. This uses no identification of the hidden key.
    pivots = {}
    for t, col in sorted(diff.items()):
        support = {t}
        while col:
            j = col.bit_length()
            if j not in pivots:
                pivots[j] = col, support
                break
            word, prev = pivots[j]
            col ^= word
            support ^= prev
    wanted = 2**32 - 1
    names = set()
    for j in sorted(pivots, reverse=True):
        if wanted >> (j - 1) & 1:
            y, s = pivots[j]
            wanted ^= y
            names ^= s
    print(
        "short column rank",
        len(pivots),
        "residual",
        wanted.bit_count(),
        "mask length",
        len(names),
        flush=True,
    )
    assert (len(pivots), wanted, len(names)) == (21, 0, 3)
    print("separating sites", sorted(names))
    if not wanted:
        for i in range(32):
            assert sum((diff[t] >> i) & 1 for t in names) % 2 == 1
    count = [sum(parity(a & t) for t in toggle) for a in range(256)]
    assert max(count) == 28
    # Replace the latent base, never the toggles, by the exact uniform law.
    # Each quadratic mask obeys the convex bound by character orthogonality.
    basis = [
        sum(
            ((u >> i) & (u >> j) & 1) << k
            for k, (i, j) in enumerate((i, j) for i in range(8) for j in range(i, 8))
        )
        for u in range(256)
    ]
    rng = Random(541)
    best = 0
    for a in [1 << t for t in range(36)] + [rng.randrange(1 << 36) for _ in range(128)]:
        vals = [1 - 2 * parity(w & a) for w in basis]
        weights = [x * x for x in transform(vals)]
        assert sum(weights) == 256**2
        target = sum(w * c for w, c in zip(weights, count))
        direct = sum(vals[u] != vals[u ^ t] for t in toggle for u in range(256))
        assert direct * 256 == target and direct <= 28 * 256
        best = max(direct, best)
    assert best == 28 * 256
    print("exact base average", F(best, 256 * 32), "diagonal", F(max(count), 32))


def rare(n, rows):
    ids, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    T = [sum((diff[t] >> j & 1) << i for i, t in enumerate(loops)) for j in range(32)]
    assert len(loops) == 8 and len(set(T)) == 8 and all(T)
    masks(diff, loops, T)
    rho = F(1, 16)
    first_answer = old.restore(clauses)
    lift = key.right_inverse(ids, B)
    # Every old flip is represented by a key. Recheck the physical old
    # equations at one independent lift per key. Only the old side uses them.
    occurrences = [sum(v >> i & 1 for v in T) for i in range(8)]
    one = Counter()
    counts = []
    for j in range(32):
        x = sum((lift[t] >> j & 1) << i for i, t in enumerate(ids))
        reply = old.restore(flip(clauses, x ^ first_answer))
        assert reply == x
        z = T[key.key(reply, B)]
        assert z == T[j]
        # Only the receiver does this search on the actual array.
        chosen = min(key.bits(z), key=lambda i: occurrences[i])
        one[occurrences[chosen]] += 1
        assert parity(z & (1 << chosen)) == 1
        # When active, start with a fresh uniform diagonal mask and fix one
        # selected bit for separation. Otherwise leave the uniform mask alone.
        fixed = Counter()
        for a in range(256):
            v = a if parity(z & a) else a ^ (1 << chosen)
            fixed[v] += 1
        probs = [(1 - rho + rho * fixed[a]) / 256 for a in range(256)]
        assert sum(probs) == 1
        gains = [sum(p for a, p in enumerate(probs) if parity(a & t)) for t in T]
        assert gains[j] == (1 + rho) / 2
        assert sum(gains) / 32 == F(1, 2) + rho / 16
        counts.append(probs)
    # Mutual information of the mask alone given the fixed layout.
    pm = [sum(p) / 32 for p in zip(*counts)]
    actual = (
        sum(float(v) * log2(float(v / q)) for p in counts for v, q in zip(p, pm)) / 32
    )
    assert one == {12: 20, 8: 8, 16: 4} and actual < 0.00247
    print("single diagonal", occurrences, one)
    print(
        "rare branch",
        rho,
        "information",
        37 * rho,
        "output",
        actual,
        "rates",
        gains[j],
        sum(gains) / 32,
    )
    return ids, first_answer, diff, key.key(first_answer, B)


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        F0, w = late.circuit(400, source=lambda: data)
    n, rows = F0.full()
    words = F0.pair(w)
    del F0
    perm, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    names, x, diff, k = rare(n, R)
    a, b = [late.relabel(i, perm) for i in words]
    assert late.satisfied(R, a, b)
    assert sum(((a >> (i - 1)) & 1) << j for j, i in enumerate(names)) == x
    assert a ^ b == sum(1 << (i - 1) for i, d in diff.items() if d >> k & 1)


if __name__ == "__main__":
    import sys

    dialogue()
    if "--signed" in sys.argv:
        signed()
