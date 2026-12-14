"""Direct adverse prefix audit and deterministic tag schedule generator."""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from recovering_coded_sat_witnesses_from_small_joint_marginals import (
    compile_tags,
    recover,
)
from weak_literal_advice import Field

P = F(1, 8)
WEIGHTS = (1, 2, 2, 3)
# For each tag record all possible paired values on true polynomials 1 and X.
CELLS = tuple((i, j, 1 - i, 1 - j) for i, j in product(range(2), repeat=2))


def tag_counts(q):
    # For mask zero the tag is constant. Every other mask is fair on X.
    n = q * q // 4
    return (n + q // 2, n - q // 2, n, n)


def direct(q, width, weights=WEIGHTS):
    # Exact counts for the four cells of tag indices, with replacement.
    sizes = tag_counts(q)
    M = q * q
    cut = F(1, 2) + F(1, 8 * width)
    tol = P / (128 * width)
    assert sum(weights) == 8
    masks = [sum(1 << j for j, x in enumerate(c) if x) for c in CELLS]

    def mass(mask):
        return F(sum(w for j, w in enumerate(weights) if mask >> j & 1), 8)

    @lru_cache(None)
    def event(mask, target):
        d = mass(mask)
        assert d >= P and d - tol >= P / 2
        nums = [mass(mask & m) for m in masks]
        # At fixed denominator each signed agreement is monotone in
        # its numerator. Check all vertices of the error box. Clip
        # only the resulting conditional sign, allowing negative inputs.
        candidates = {d - tol, d, d + tol}
        for n in nums:
            for x in [n - tol, n + tol]:
                if d - tol <= x <= d + tol:
                    candidates.add(x)
        signs = [(-1) ** c[target] for c in CELLS]
        true = sum(w * s * (1 - 2 * n / d) for w, s, n in zip(sizes, signs, nums, strict=True)) / M
        worst = 1
        err = 0
        for a in candidates:
            val = 0
            for w, s, y in zip(sizes, signs, nums, strict=True):
                ys = [s * max(-1, min(1, 1 - 2 * (y + e) / a)) for e in (-tol, tol)]
                err = max(err, *[abs(z - s * (1 - 2 * y / d)) for z in ys])
                val += w * min(ys)
            worst = min(worst, F(val, M))
        assert err <= F(1, 16 * width)
        h = (true + 1) / 2
        if h > cut:
            assert worst > F(1, 8 * width)
            scale = 16 * width * q
            assert q * scale * worst - q > q * q
        return h, worst

    for target in [0, 1]:
        pending = Counter({(15, False): 1})
        hits = []
        for j in range(width):
            new = Counter()
            for (mask, past), count in pending.items():
                h, worst = event(mask, target)
                if h > cut:
                    hits.append(worst)
                for cell, m, n in zip(CELLS, masks, sizes, strict=True):
                    child = mask & (m if cell[target] else ~m)
                    new[child, past or h > cut] += count * n
            pending = new
        fail = sum(v for (_, hit), v in pending.items() if not hit)
        assert sum(pending.values()) == M**width
        assert F(fail, M**width) <= cut**width / P
        if q == 4 and weights == WEIGHTS:
            assert fail == (3456 if target == 0 else 0)
        if weights != (1, 2, 2, 3) and target == 0:
            assert event(15, target)[0] == cut
        print(
            "exact",
            q,
            width,
            target,
            "root",
            event(15, target),
            "weak",
            fail,
            M**width,
            "worst strong",
            min(hits),
        )


def form_controls():
    field = Field(7)
    # Two solutions of XOR, uniquely completed into ternary clauses.
    rows = [[(1, b), (2, b)] for b in [0, 1]]
    clauses, tags, complete = compile_tags(rows, field, 2)
    msgs = [(1, 0), (0, 1)]
    regs = [complete(m) for m in msgs]
    cells = [((a & 1), (a & x).bit_count() % 2) for x, a in product(range(4), repeat=2)]
    assert Counter(cells) == Counter(
        dict(zip(product(range(2), repeat=2), tag_counts(4), strict=True))
    )
    for t, c in zip(tags, cells, strict=True):
        assert tuple(w[t] for w in regs) == c

    def ok(w):
        return all(any(w[i] == v for i, v in row) for row in clauses)

    assert all(map(ok, regs))
    # Keep valid old bits and gates on noise, complement their tags.
    for w in regs[:]:
        z = list(w)
        for t in tags:
            z[t] ^= 1
        assert not ok(z)
        regs.append(z)
    for m in product(range(2), repeat=2):
        assert ok(complete(m)) == (m in msgs)
    estimates = 0
    for width in [4, 3]:
        for which, direction in product(range(2), (-1, 1)):

            def ask(event, which=which, direction=direction, width=width):
                nonlocal estimates
                estimates += 1
                assert len(event) <= width
                val = F(
                    sum(
                        w
                        for w, z in zip(WEIGHTS, regs, strict=True)
                        if all(z[j] == b for j, b in event)
                    ),
                    8,
                )
                # The last bit may be a repeat or a contradiction.
                error = direction
                if len(event) == width:
                    error = (-1) ** regs[which][event[-1][0]]
                return val + error * P / (128 * width)

            schedule = [tags[0], tags[1], tags[0], tags[1]][:width]
            listed, _ = recover(field, 2, tags, ask, schedule, P, scale=2)
            assert {m for m in listed if ok(complete(m))} == set(msgs)
    checked = 0
    admitted = set()
    width = width_for(P)
    bits, _ = sizes_for(4, width - 1)

    def query(event):
        nonlocal checked
        checked += 1
        val = F(
            sum(
                w
                for w, z in zip(WEIGHTS, regs, strict=True)
                if all(z[j] == bit for j, bit in event)
            ),
            8,
        )
        return val + (-1) ** sum(i + b for i, b in event) * P / (128 * width)

    for seed in range(1 << bits):
        positions = scheduled(field.q, width - 1, seed)
        # The parent uses prefixes up to one short of the list length.
        schedule = [tags[i] for i in positions] + [tags[0]]
        found, _ = recover(field, 2, tags, query, schedule, P, scale=2)
        admitted.update(m for m in found if ok(complete(m)))
    assert admitted == set(msgs)
    print("verified", len(clauses), len(tags), estimates, "batch", 1 << bits, checked)


def width_for(p):
    if not 0 < p <= 1:
        raise ValueError(p)
    j = 1
    while p * j * (1 << (j - 1)) < 1:
        j += 1
    return j


def sizes_for(q, t, *, force=False):
    if q < 2 or q & (q - 1) or t < 1:
        raise ValueError((q, t))
    lg = (t - 1).bit_length()
    s = 2 * (q.bit_length() - 1)
    levels = []
    for j in range(lg):
        e = 3 * (1 << j) + 3 + lg + (s - 1).bit_length()
        # Full independent second seed can cost less at small lengths.
        extra = 2 * e if force else min(2 * e, s)
        levels.append((s, extra, e))
        s += extra
    return s, levels


def times(x, y, f):
    v = 0
    while x:
        if x & 1:
            v ^= y
        x >>= 1
        y <<= 1
        if y.bit_length() == f.bit_length():
            y ^= f
    return v


@lru_cache(None)
def modulus(e):
    for f in range((1 << e) + 1, 2 << e, 2):
        for p in range(3, 2 << (e // 2), 2):
            a = f
            while a.bit_length() >= p.bit_length():
                a ^= p << (a.bit_length() - p.bit_length())
            if not a:
                break
        else:
            return f
    raise AssertionError(e)


def shift(n, e, seed):
    f = modulus(e)
    x, y = divmod(seed, 1 << e)
    z = 1
    out = 0
    for i in range(n):
        out |= ((z & y).bit_count() % 2) << i
        z = times(z, x, f)
    return out


def scheduled(q, t, seed, *, force=False):
    if not t:
        return ()
    size, levels = sizes_for(q, t, force=force)
    if not 0 <= seed < 1 << size:
        raise ValueError(seed)

    def leaves(j, w):
        if j == 0:
            return (w,)
        s, extra, e = levels[j - 1]
        coins, v = divmod(w, 1 << s)
        v2 = coins if extra == s and not force else v ^ shift(s, e, coins)
        return leaves(j - 1, v) + leaves(j - 1, v2)

    return leaves(len(levels), seed)[:t]


def pair_check():
    # Execute the compressed branch even when raw independent bits
    # are cheaper. Use a histogram of all shifts, all starting indices
    # and all agreement sets, without assuming a SAT distribution.
    bits, levels = sizes_for(4, 2, force=True)
    assert levels == [(4, 18, 9)]
    shifts = Counter(shift(4, 9, u) for u in range(1 << 18))
    for w in range(1, 16):
        assert (
            abs(sum((-1) ** ((u & w).bit_count() % 2) * n for u, n in shifts.items()))
            <= 2**18 // 128
        )
    for seed in range(0, 1 << bits, 1297):
        x, y = scheduled(4, 2, seed, force=True)
        assert x == seed % 16 and (x ^ y) == shift(4, 9, seed // 16)
    mass = [0] * (1 << 16)
    for m in range(1, 1 << 16):
        x = (m & -m).bit_length() - 1
        rest = m ^ (1 << x)
        mass[m] = (
            mass[rest] + shifts[0] + 2 * sum(shifts[x ^ y] for y in range(16) if rest >> y & 1)
        )
        h = max(m.bit_count(), 2)
        assert mass[m] * 16 * 256 <= 17 * h * h * (1 << bits)
    assert mass[-1] == 1 << bits
    print("agreement sets", len(mass), "forced seed", bits, "shifts", len(shifts))


def accounting():
    for c in range(1, 129):
        p = F(1, 2**c)
        w = width_for(p)
        t = w - 1
        assert w <= c + 1 and w * 2**t * p >= 1
        r = F(1, 2) + F(1, 8 * w)
        # Bound the negative weight for all words, including h<1/8.
        assert F(8, 7) * max(r * F(1, 8) ** t, r**w / (2 * w)) < p * (1 - r)
        # Running b-1 matches on a planted atom amid fair noise.
        if c > 6:
            b = w - 5
            conditional = p / (p + (1 - p) * F(1, 2) ** (b - 1))
            assert conditional + F(b - 1, 16384**2) <= F(1, 4 * b)
    for q, c in [(16, 8), (16384, 3), (16384, 8), (65536, 12), (1 << 40, 40), (1 << 80, 128)]:
        t = width_for(F(1, 2**c)) - 1
        bits, levels = sizes_for(q, t)
        raw = t * (q * q - 1).bit_length()
        print("tag field", q, "p exponent", c, "width", t + 1, "seed", bits, "raw", raw)
        for seed in (0, (1 << bits) - 1, 1234):
            # Full modulus construction only at modest widths.
            if max((e for _, _, e in levels), default=0) > 20:
                continue
            tags = scheduled(q, t, seed)
            assert len(tags) == t and all(0 <= v < q * q for v in tags)


if __name__ == "__main__":
    form_controls()
    direct(4, 4)
    direct(4, 4, (1, 4, 1, 2))
    for width in (3, 4):
        direct(16384, width)
    pair_check()
    accounting()
