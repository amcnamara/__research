"""Rebuild the two signed return clocks in the original error coordinates.

Only the duration file is read from the clock construction. The finite powers
are certified at their given center and throughout its fitted correction box.
Use both releases of the full movement label including the inactive flips.
"""

from collections import Counter
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

import numpy as np

N = 239
TEMPERATURES = F(780069, 33554432), F(3124503, 134217728)
ROWS = ((1, 60), (2, 59), (4, 59), (6, 1), (0, 60))
BITS = 224
S = 1 << BITS


def fixed(x):
    return int(x * S // 1)


def root(x):
    return isqrt(int(x * S * S // 1))


def identity(n):
    return np.eye(n, dtype=object) * S


def density(w, d):
    return [w ** i.bit_count() for i in range(1 << d)]


def state(w, d, marked):
    p = density(w, d)
    z = sum(p)
    phase = [(1, 0), (1, 1), (0, 1), (-1, 1)]
    out = []
    for i, u in enumerate(p):
        a, b = phase[i.bit_count() if marked else 0]
        t = root(u / z / (a * a + b * b))
        out.append([a * t, b * t])
    return np.array(out, dtype=object)


def field(w, d, flips):
    p = density(w, d)
    a = np.zeros((len(p), len(p)), dtype=object)
    for mask, n in flips:
        for i, u in enumerate(p):
            j = i ^ mask
            if i == j:
                continue
            v = p[j]
            a[i, i] += fixed(n * v / (u + v))
            a[i, j] -= root(n * n * u * v / (u + v) ** 2)
    assert np.array_equal(a, a.T)
    return a


def exponential(h, t):
    # Real and imaginary parts of exp(i t h) via direct Taylor and squaring.
    assert 0 < t < 6400 and h.shape[0] <= 4
    assert 2 * S < 32**43 * factorial(43)
    x = (h * t.numerator) // (t.denominator * (1 << 25))
    eye = identity(len(h))
    u, v = eye, eye * 0
    for j in range(42, 0, -1):
        u, v = eye - (x @ v) // (j * S), (x @ u) // (j * S)
    for _ in range(25):
        u, v = (u @ u - v @ v) >> BITS, (u @ v + v @ u) >> BITS
    return u, v


def energ(h, x):
    return F(sum(((h @ x) * x).flat), S**3)


def move(h, t, x):
    a, b = exponential(h, t)
    return ((a @ x) + (b @ x) @ np.array([[0, 1], [-1, 0]], dtype=object)) >> BITS


def clock(path):
    with path.open() as f:
        assert next(f).strip().split() == ["cold_first", "hot_first"]
        times = list(zip(*(list(map(F, row.split())) for row in f), strict=True))
    assert len(times) == 2 and all(len(t) == 1134 for t in times)
    return times


def calibrate(first, seq, digits=None):
    if digits is not None:
        seq = [F(round(t * (1 << digits)), 1 << digits) for t in seq]
    data = [[field(w, 1, [(1, 60)]), field(w, 2, [(1, 59), (2, 59), (3, 1)])] for w in TEMPERATURES]
    states = [state(TEMPERATURES[1], d, True) for d in (1, 2)]
    reverse = states
    powers = []
    margins = []
    assert sum(seq) < 4130000
    for j, t in enumerate(seq):
        b = (first + j) % 2
        e = sum(energ(h, x) for h, x in zip(data[b], states))
        assert 0 < e < 180
        square = t * t * e * (4 * N - e)
        k = isqrt(int(square)) + 1
        if (2 * k - 1) ** 2 > 4 * square:
            k -= 1
        assert 0 <= k < 1 << 19
        margin = F(1, 2) - abs(F(root(square), S) - k)
        assert margin > F(1, 1 << (14 if digits is None else 15)) + F(1, 1 << 52)
        margins.append(margin)
        powers.append(k)
        states = [move(h, t, x) for h, x in zip(data[b], states)]
        if digits is None:
            reverse = [move(h, t, x) for h, x in zip(data[1 - b], reverse)]
    target = [state(TEMPERATURES[first], d, False)[:, 0] for d in (1, 2)]

    def residual(y):
        # Component orthogonal to the ground line in each of the two factors.
        return [
            F(sum((x * S**2 - g[:, None] * (g @ x)).flat[i] ** 2 for i in range(x.size)), S**6)
            for g, x in zip(target, y)
        ]

    if digits is not None:
        return powers
    a, z = residual(states), residual(reverse)
    assert max(a) < F(1, 1 << 300) and min(z) > F(1, 1000)
    assert sum(powers) == [98594895, 90088173][first]
    print(
        "clock",
        first,
        "sum",
        sum(powers),
        "max",
        max(powers),
        "min margin",
        float(min(margins)),
        margins.index(min(margins)),
        "center residuals squared",
        *[float(y) for y in a],
        "negative",
        *[float(y) for y in z],
        flush=True,
    )
    return powers


def arc(w):
    # Row basis grouped by the six actual direction classes. Keep both holds.
    p = density(w, 3)
    flips = [(0, 0), *ROWS]
    assert sum(n for mask, n in flips) == N
    A = np.zeros((48, 8), dtype=object)
    R = np.zeros((48, 48), dtype=object)
    swap = [8 * i + (j ^ mask) for i, (mask, count) in enumerate(flips) for j in range(8)]
    for j, u in enumerate(p):
        moves = [F(n, 2 * N) * p[j ^ mask] / (u + p[j ^ mask]) for mask, n in ROWS]
        vals = [root(q) for q in [1 - sum(moves), *moves]]
        A[j::8, j] = vals
        vals[0] += S
        v = np.array(vals, dtype=object)
        R[j::8, j::8] = np.outer(v, v) // v[0] - identity(6)
    walk = (((2 * A @ A.T) >> BITS) - identity(48))[swap]
    powers = [walk]
    for i in range(18):
        powers.append((powers[-1] @ powers[-1]) >> BITS)
    return A, powers, R


def release(rho, k):
    # Reals suffice since all operators and requested tests are real.
    return sum(m @ rho @ m.T for m in k.reshape((6, 8, 8))) >> (2 * BITS)


def directions(baths, first, powers, pay):
    start = state(TEMPERATURES[1], 3, True)
    raw = reflected = (start @ start.T) >> BITS
    shifted = None
    for j, k in enumerate(powers):
        cols, steps, reflection = baths[(first + j) % 2]
        while k:
            take = k & -k
            cols = (steps[take.bit_length() - 1] @ cols) >> BITS
            k -= take
        if first and j == 526:
            shifted = release(raw, (steps[0] @ cols) >> BITS)
        elif shifted is not None:
            shifted = release(shifted, cols)
        raw = release(raw, cols)
        if first and j == 526:
            delta = F(sum(abs(x) for x in (shifted - raw).diagonal()), 2 * S)
            assert F(36055, 10**7) < delta < F(36056, 10**7)
            print("immediate diagonal distance", float(delta), flush=True)
        reflected = release(reflected, (reflection @ cols) >> BITS)
    g = state(TEMPERATURES[first], 3, False)[:, 0]
    for row in raw, reflected:
        assert abs(row.trace() - S) < 1 << 80
        assert min(row.diagonal()) > 0
    probs = tuple(F(g @ r @ g, S**3) for r in (raw, reflected))
    print(
        "ground overlaps",
        first,
        *map(float, probs),
        "diag",
        *[round(x / S, 12) for x in raw.diagonal()],
        flush=True,
    )
    values = tuple(
        sum(x * F(y, S) for x, y in zip(pay, row.diagonal())) for row in (raw, reflected)
    )
    for v, e in zip(probs, ((97130129, 99999983), (97352928, 99999966))[first]):
        assert abs(10**8 * v - e) < F(499, 1000)
    assert abs(10**8 * values[0] - [47243706, 47243704][first]) < F(499, 1000)
    assert abs(10**8 * values[1] - 47243701) < F(499, 1000)
    print("complete native passes", first, *map(float, values), flush=True)
    if shifted is not None:
        alt = F(g @ shifted @ g, S**3)
        passed = sum(x * F(y, S) for x, y in zip(pay, shifted.diagonal()))
        assert max(abs(alt - probs[0]), abs(passed - values[0])) < F(1, 1 << 145)
        print(
            "extra power at index 526",
            float(alt),
            float(passed),
            "differences",
            float(alt - probs[0]),
            float(passed - values[0]),
            flush=True,
        )


def bank(fixed_site=None, value=0):
    # Dynamic program on the individual literal pairs. Maintain signed
    # excesses of all-zero and all-one pairs and the total agreements.
    C = Counter({(0, 0, 0): 1})
    W = {key: 0 for key in C}
    for j in range(30):
        sign = 1 if j < 15 else -1
        d = Counter()
        words = {}
        for (u, v, c), count in C.items():
            for pair in range(4):
                if (
                    fixed_site is not None
                    and fixed_site // 2 == j
                    and ((pair >> (fixed_site % 2)) & 1) != value
                ):
                    continue
                key = (u + sign * (pair == 0), v + sign * (pair == 3), c + (pair == 0 or pair == 3))
                d[key] += count
                words[key] = W[u, v, c] | (pair << (2 * j))
        C, W = d, words
    answer = [{} for _ in range(2)]
    for (u, v, c), cnt in C.items():
        out = answer[1 - (c % 2)]
        cost = (c - abs(u) - abs(v)) // 2
        assert cost >= 0 and 2 * cost + abs(u) + abs(v) == c
        out[cost] = (out.get(cost, (0,))[0] + cnt, W[u, v, c])
    assert all(
        sum(x for x, _ in row.values()) == 1 << (59 - (fixed_site is not None)) for row in answer
    )
    return answer


def prices():
    full = bank()
    shared = [(bank(59, h), bank(0, h)) for h in (0, 1)]
    mass = []
    controls = {}
    for x in range(8):
        cost = {}
        for left, right in shared:
            val = {0: (1, 0)}
            for pool, start, weight in (
                (full[x & 1], 0, 8),
                (left[x >> 1 & 1], 60, 8),
                (right[x >> 2], 119, 8),
            ):
                acc = {}
                for a, (ka, wa) in val.items():
                    for b, (kb, wb) in pool.items():
                        j = a + weight * b
                        acc[j] = (acc.get(j, (0,))[0] + ka * kb, wa | (wb << start))
                val = acc
            for a, (ka, wa) in val.items():
                for pool in full:
                    for b, (kb, wb) in pool.items():
                        j = a + 123 * b
                        cost[j] = (cost.get(j, (0,))[0] + ka * kb, wa | (wb << 179))
        assert sum(a for a, b in cost.values()) == 1 << 236
        good = [j for j in cost if 16 * j < 45 * 294]
        bad = [j for j in cost if j not in good]
        assert (max(good), min(bad)) == (826, 828)
        for j in (max(good), min(bad)):
            word = cost[j][1]
            assert (
                sum(
                    (1 - ((word >> r) & ((1 << 60) - 1)).bit_count() % 2) << i
                    for i, r in enumerate((0, 60, 119))
                )
                == x
            )
            controls[x, j] = word
        frac = F(sum(cost[j][0] for j in good), 1 << 236)
        assert F(4724368, 10**7) < frac < F(4724438, 10**7)
        mass.append(frac)
    print("sector rates", *[round(float(z), 12) for z in mass])
    print("boundary", sorted(controls), flush=True)
    return mass, controls


def physical(controls, decorated):
    from random import Random

    from check_sat_loss_at_five_row_junctions import print_native
    from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
    from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
    from recovering_signed_five_row_paths import recover_printed_junctions

    stars = []
    for i, k in ((1, 8), (61, 8), (120, 8), (180, 123)):
        for _ in range(k):
            for s in (1, -1):
                stars.append((len(stars), [s * j for j in range(i, i + 60)]))
    original = ordinary_rows(stars)
    rows = [row for block in print_native(original, decorated)[2] for row in block]
    # Reproduce the signed permutations and row order of the public controls.
    rng = Random(525156 + decorated)
    sites = sorted({abs(x) for row in rows for x in row})
    names = sites.copy()
    rng.shuffle(names)
    renaming = {a: (-1 if rng.randrange(2) else 1) * b for a, b in zip(sites, names)}
    printed = []
    for row in rows:
        r = [renaming[abs(x)] * (1 if x > 0 else -1) for x in row]
        rng.shuffle(r)
        printed.append(tuple(r))
    rng.shuffle(printed)
    assert len(printed) == (220500 if decorated else 167580)
    received, mode, _ = recover_printed_junctions(printed)
    assert mode == decorated
    # Check the gauge and moved variable names against the signed output,
    # without supplying the recovered graph parser our producer's inverse.
    inverse = {abs(v): i * (1 if v > 0 else -1) for i, v in renaming.items()}
    pulled = Counter(tuple(inverse[abs(v)] * (1 if v > 0 else -1) for v in row) for row in received)
    assert pulled == Counter(original)
    for (_, expected), w in controls.items():
        word = {i + 1: (w >> i) & 1 for i in range(N)}
        for i in range(294):
            block = original[30 * i : 30 * i + 30]
            charge = [
                sum(
                    all((word[abs(u)] == (u < 0)) for u in row[1:])
                    for row in block
                    if bit == (row[0] < 0)
                )
                for bit in (0, 1)
            ]
            word[abs(block[0][0])] = int(charge[0] > charge[1])
        full = lift_named_word(original, word, decorated)
        moved = {abs(v): full[i] ^ (v < 0) for i, v in renaming.items()}
        assert len(moved) == len(full)
        loss = sum(not any(moved[abs(a)] ^ (a < 0) for a in row) for row in printed)
        assert loss == expected
    print("numbered", len(printed), len(controls), flush=True)


def main():
    assert 1 + 8 * (2 * N + 6401 * 414 * 179 * 1134) < 1 << (56 - 14)
    assert 4 * N * 179 < 414**2
    pay, controls = prices()
    for decorated in (False, True):
        physical(controls, decorated)
    baths = list(map(arc, TEMPERATURES))
    seed = Path(__file__).with_name("joint_signed_sat_clock_seed.tsv")
    for first, times in enumerate(clock(seed)):
        powers = calibrate(first, times)
        for digits in (25, 26, 27, 28):
            tentative = calibrate(first, times, digits)
            diff = [(j, x, y) for j, (x, y) in enumerate(zip(powers, tentative)) if x != y]
            assert diff == ([(526, 41622, 41623)] if first and digits == 27 else [])
            print("rounded", first, digits, diff, flush=True)
        directions(baths, first, powers, pay)


if __name__ == "__main__":
    main()
