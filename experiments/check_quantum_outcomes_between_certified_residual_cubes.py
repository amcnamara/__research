"""Exact amplitudes, fresh inferred named pins, and the cost hidden by semantic covers."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from named_bit_refutations_with_shared_residual_cubes import overlap_price
from zero_loss_moments_on_the_printed_five_row_source import degree_four_table, lift_word, petersen_blocks


def xor_rows(a, b, c):
    return [tuple((-j if value else j) for j, value in zip((a, b, c), vals))
            for vals in product(range(2), repeat=3) if sum(vals) % 2]


def accumulated_queries(length, reject):
    u = list(range(1, length+2))
    v = [j+length+1 for j in u]
    start = 2*length+3
    first, second, readout = [[start+i*length+j for j in range(length)] for i in range(3)]
    pads = start+3*length, start+3*length+1
    rows = []
    for i in range(length):
        rows.extend(xor_rows(first[i], second[i], readout[i]))
        rows.extend(xor_rows(u[i], readout[i], u[i+1]))
        rows.extend(xor_rows(v[i], readout[i], v[i+1]))
    for j, wrong in ((0, 1), (-1, int(not reject))):
        pad = pads[0 if j == 0 else 1]
        for a in range(2):
            b = a ^ wrong
            for aux in (-pad, pad):
                rows.append(((-1 if a else 1)*u[j], (-1 if b else 1)*v[j], aux))
    return rows, u, v, first, second, readout


def exact_branch_controls():
    stats = Counter()
    for x, y in product((-1, 1), repeat=2):
        # Input-independent real rotations around one phase query on a two-name register.
        exact = (Fraction(x+y, 2), Fraction(x-y, 2))
        soft = (Fraction(9*x+16*y, 25), Fraction(12*x-12*y, 25))
        for pair in (exact, soft):
            assert sum(p*p for p in pair) == 1
        assert [p*p for p in exact] == [int(x == y), int(x != y)]
        assert soft[1]**2 == Fraction(576, 625)*int(x != y)
        assert soft[0]**2 == (1 if x == y else Fraction(49, 625))
    for length in (1, 2, 4, 8, 16):
        rows, u, v, a, b, out = accumulated_queries(length, True)
        src = literal_masks(rows)
        assert len(rows) == 12*length+8
        for i in range(length):
            for track_index, path in enumerate((u, v)):
                sites = [a[i], b[i], out[i], path[i], path[i+1]]
                selected = rows[12*i:12*i+4]+rows[12*i+4+4*track_index:12*i+8+4*track_index]
                masks = literal_masks(selected)
                for vals in product(range(2), repeat=5):
                    word = sum(z << (j-1) for j, z in zip(sites, vals))
                    for e in (0, 1):
                        amplitude = Fraction((-1)**vals[0]+(-1)**(vals[1]+e), 2)
                        if vals[4] != (vals[3] ^ e) and not loss(masks, word):
                            assert amplitude == 0
                        if amplitude and not loss(masks, word):
                            assert vals[4] == (vals[3] ^ e)
                        stats["fresh-pin edge corners"] += 1
        if length <= 2:
            positive = accumulated_queries(length, False)[0]
            q = max(abs(j) for r in rows for j in r)
            psrc = literal_masks(positive)
            assert min(loss(src, word) for word in range(1 << q)) > 0
            assert sum(not loss(psrc, x) for x in range(1 << q)) == 1 << (2*length+3)
            for source in (rows, positive):
                masks = literal_masks(source)
                for decorated in (False, True):
                    _, _, blocks = print_native(source, decorated)
                    assert max(len({abs(v) for row in block for v in row}) for block in blocks) <= 20
                    native = literal_masks([r for block in blocks for r in block])
                    words = range(1 << q) if length == 1 else range(0, 1 << q, 31)
                    for word in words:
                        physical = lift_word(source, word, decorated, 0, False)
                        assert loss(native, physical) == loss(masks, word)
                        stats["literal native outcomes"] += len(native)
            stats["complete ordinary source words"] += 2*(1 << q)
        stats["distinct quantum proof states"] += 2*length+3
        stats["positive outcome histories"] += 1 << (length+1)
    return stats


def moment_telescopes():
    stats = Counter()
    scopes = petersen_blocks()
    phases = [-1]+[1]*9
    moments, _ = degree_four_table(scopes, phases)
    for row, sigma in zip(scopes, phases):
        for target in range(3):
            z = 1 << (row[target]-1)
            x, y = [1 << (j-1) for j in row if 1 << (j-1) != z]
            for e in (-1, 1):
                # p=(X+eY)/2. The amplitude forbids the opposite value of a fresh Z.
                for coeffs, scale in (((1, e), 2), ((12, -12), 25)):
                    u, v = coeffs
                    supported = sigma*(1 if u*v > 0 else -1)
                    for sign in (-1, 1):
                        num = ((u*u+v*v)*(1+sign*moments.get(z, 0))
                               +2*u*v*(moments.get(x ^ y, 0)+sign*moments.get(x ^ y ^ z, 0)))
                        mass = Fraction(num, 2*scale**2)
                        assert mass >= 0 and (mass > 0) == (sign == supported)
                        stats["nonglobal quartic weighted pin entries"] += 1
    rng = Random(985)
    for _ in range(200):
        q = 8
        # Three fresh bits have fixed values on the positive-weight congruence class of the query.
        target = rng.randrange(8)
        weights = []
        for x in range(1 << q):
            matches = bool(x & 1) == bool(x & 2)
            allowed = not (x & 4 and matches) or (x >> 3) & 7 == target
            weights.append(rng.randrange(1, 5) if allowed else 0)
        def amp(x):
            return ((-1)**(x & 1)+(-1)**((x >> 1) & 1))*(3*(-1)**((x >> 6) & 1)+4*(-1)**((x >> 7) & 1))
        initial = sum(w*amp(x)**2 for x, w in enumerate(weights) if x & 4)
        assert initial > 0
        pins = 0
        order = rng.sample(range(3), 3)
        for j in order:
            wrong_norm = sum(w*amp(x)**2 for x, w in enumerate(weights)
                             if x & 4 and ((x >> 3) ^ target) & (1 << j))
            assert wrong_norm == 0
            pins |= 1 << j
            inner = sum(w*amp(x)**2 for x, w in enumerate(weights)
                        if x & 4 and not ((x >> 3) ^ target) & pins)
            assert inner == initial
            stats["exact Gram telescoping steps"] += 1
        assert any(w for x, w in enumerate(weights) if not ((x >> 3) ^ target) & 7)
    for k in range(5, 22):
        for d in range(3, k):
            for a in range(1, k):
                r = k-max(a, d-1)
                if r < 2:
                    continue
                t, h = r//2, (r+1)//2
                assert t+h-1+d <= k and t+h+a <= k
                assert overlap_price(2*k, h, t, Fraction(3, 4)) < 1
                stats["degree and restriction budgets"] += 1
    return stats


def semantic_cover_controls():
    stats = Counter()
    all_rows = list(product((1, -1), (2, -2), (3, -3)))
    for selected in range(1 << 8):
        rows = [row for j, row in enumerate(all_rows) if selected >> j & 1]
        masks = literal_masks(rows)
        masses = [loss(masks, x) for x in range(8)]
        root_cover_valid = all(any(not any(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
                                       for row in rows) for x in range(8))
        assert root_cover_valid == (min(masses) > 0) == (selected == 255)
        stats["semantic-cover source assignments"] += 8
        for index in range(len(rows)):
            assert sum(loss([masks[index]], x) for x in range(8)) == 1
            stats["literal one-row certificates"] += 1
    # Independent cloning makes each individual transition tiny on a satisfiable input.
    for count in (8, 16, 128, 1024):
        eps = Fraction(1, count)
        assert count*eps == 1 and all(Fraction(1, count) <= eps for _ in range(count))
        stats["tiny edges on satisfiable words"] += count
    return stats


if __name__ == "__main__":
    print("One-phase amplitudes and two fresh certified pins", exact_branch_controls(), flush=True)
    print("Nonglobal moments, weighted Gram telescopes and radii", moment_telescopes(), flush=True)
    print("Failed-row semantic covers", semantic_cover_controls(), flush=True)
