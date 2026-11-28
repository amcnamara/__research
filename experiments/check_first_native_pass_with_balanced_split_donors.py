"""Verify the dummy passage clock, joint fluctuations and literal native coupling."""

from fractions import Fraction as F
from random import Random

from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from first_native_pass_with_balanced_split_donors import (
    ALT, DESC, MARKS, curve, half_crossing, neutral_polynomial, poisson_atoms,
)
from walking_after_mandatory_occurrence_splitting import SplitRows


def local_checks():
    marks = 0
    for x, options in enumerate(MARKS):
        assert len(options) == 9
        s = x.bit_count()
        potential = s*(6-s)
        drift = sum(y.bit_count()*(6-y.bit_count()) - potential for y, _ in options)
        assert drift == -2*DESC[x]
        assert sum(r for _, r in options) == 3*DESC[x]
        assert all(DESC[y] <= DESC[x] for y, _ in options)
        marks += len(options)
    assert neutral_polynomial()[0] == (1512, 3876, 3804, 1848, 471, 60, 3)
    paths = [(ALT, 0)]
    for ticks in range(5):
        atom = poisson_atoms(ticks)[-1]
        assert atom[0] == sum(DESC[x] for x, j in paths)
        assert atom[4:] == (sum(j for x, j in paths), sum(j*j for x, j in paths),
                            sum(DESC[x]*j for x, j in paths))
        if ticks < 4:
            paths = [(y, j+r) for x, j in paths for y, r in MARKS[x]]
    return marks, len(paths)


def numerical_check():
    lo, hi = half_crossing(26)
    assert F(788884, 100000) < lo < hi < F(788885, 100000)
    raw = curve(lo)
    delta = 160*(hi-lo)
    vals = [(a-delta, b+delta) for a, b in raw]
    # On [7,8], rate of a score change is at most 2, and total registration rate at most 3.
    # Each raw mean therefore has derivative below 160 in absolute value, including E[J²].
    h, area, sq, slope, count, count_sq, cross = vals
    assert F(793875, 100000) < area[0] <= area[1] < F(793877, 100000)
    def sub(a, b):
        return a[0]-b[1], a[1]-b[0]
    def mul(a, b):
        corners = [x*y for x in a for y in b]
        return min(corners), max(corners)
    def add(a, b):
        return a[0]+b[0], a[1]+b[1]
    h = (F(1, 2), F(1, 2))
    vc = sub(sq, mul(h, h))
    vj = sub(count_sq, mul(count, count))
    cov = sub(cross, mul(h, count))
    inverse = (1/slope[1], 1/slope[0])
    vt = mul(vc, mul(inverse, inverse))
    joint = add(mul(cov, inverse), mul(h, vt))
    vi = add(add(vj, mul((1, 1), mul(cov, inverse))), mul(mul(h, h), vt))
    for (a, b), l, u in ((vt, 114, 115), (joint, 73, 74), (vi, 54, 55)):
        assert l < a <= b < u
    for t in (0, 1, 4, 6, 8, 12, 16):
        data = curve(t, 128)
        a, b = data[1]
        c, d = data[4]
        assert max(a, c) <= min(b, d)
    return float(lo), float(hi), float(area[0]), float(area[1])


def literal_paths(k, seed, ticks):
    rng = Random(seed)
    model = SplitRows(frontend(k, oriented_graph(k, rng)))
    rows = model.effective
    site = {}
    for name, fiber in model.fibers.items():
        u = (name-1)//2 if name <= 4*k else (name-4*k-1)//3
        for bit in fiber:
            site[bit] = u
    old = {v: n for n, fiber in model.fibers.items() for v in fiber}
    dummies = [model.fibers[4*k+3*i+3] for i in range(k)]
    shadow = [ALT]*k
    bits = [0]*model.clones
    for fiber in dummies:
        for i, v in enumerate(fiber):
            bits[v-1] = (ALT >> i) & 1
    alive = {0, k}
    for u in alive:
        for v in model.fibers[2*u+1]:
            bits[v-1] = 1
        slots = (3, 4, 5) if u < k else (0, 1, 2)
        for s in slots:
            bits[model.fibers[2*u+2][s]-1] = 1
    names = {(fiber[i], fiber[(i+1) % 6]): (u, i) for u, fiber in enumerate(dummies) for i in range(6)}
    rep = {i: names[-r[0], r[1]] for i, r in enumerate(rows) if len(r) == 2 and (-r[0], r[1]) in names}
    actual_reg = shadow_reg = mismatches = inspected = 0
    for tick in range(ticks):
        i, choice = rng.randrange(len(rows)), rng.randrange(3)
        row = rows[i]
        actual = not any(bits[abs(v)-1] ^ (v < 0) for v in row)
        dummy = False
        if i in rep:
            u, pos = rep[i]
            other = (pos+1) % 6
            dummy = bool(shadow[u] >> pos & 1 and not shadow[u] >> other & 1)
            if dummy and choice != 2:
                shadow[u] ^= 1 << (pos if choice == 0 else other)
        if actual != dummy:
            mismatches += 1
            assert site[abs(row[0])] in alive
        actual_reg += actual
        shadow_reg += dummy
        if actual and choice < len(row):
            variable = abs(row[choice])
            bits[variable-1] ^= 1
            if old[variable] <= 4*k and bits[variable-1]:
                alive.add(site[variable])
        if tick % 17 == 0:
            score, _ = model.projected(bits)
            neutral = sum(DESC[x] for x in shadow)
            assert abs(score-neutral) <= 29*len(alive)
            assert abs(actual_reg-shadow_reg) <= mismatches
            for u in range(k):
                if u not in alive:
                    assert all(bits[v-1] == (shadow[u] >> j & 1)
                               for j, v in enumerate(dummies[u]))
            inspected += 1
    return inspected, actual_reg, shadow_reg, mismatches


if __name__ == '__main__':
    print("Uniformized dummy marks and four-tick marked paths", local_checks())
    print("Strict half-threshold clock and steps per site", numerical_check())
    for k in (4, 8, 32):
        print("Printed coupled observations, native/shadow registrations and differences",
              k, literal_paths(k, 884325+k, 18000))
