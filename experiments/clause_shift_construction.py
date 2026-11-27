"""Finite exact controls for clause-addressed fingerprints and local reference lists."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def parity(mask):
    return mask.bit_count() & 1


def local_row(word, scope):
    return sum(((word >> site) & 1) << i for i, site in enumerate(scope))


def lift(row, scope):
    return sum(((row >> i) & 1) << site for i, site in enumerate(scope))


def hadamard(values):
    out = values.copy()
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for j in range(start, start + step):
                out[j], out[j + step] = out[j] + out[j + step], out[j] - out[j + step]
        step *= 2
    return out


def fingerprint_checks():
    formula = [((0, 1, 2), 3), ((1, 2, 3), 6), ((0, 2, 3), 2)]
    m, n = len(formula), 4
    addresses = 1 << (m - 1).bit_length()
    data_size = 1 << (n + 1)
    values = []
    for e, form, word, layer in product(range(addresses), range(8), range(1 << n), range(2)):
        label = 0
        if e < m and form:
            scope, bad = formula[e]
            label = parity(form & local_row(word, scope)) ^ (layer * (1 ^ parity(form & bad)))
        values.append(label)

    size = len(values)
    # Measure only the Fourier row on the layer and word coordinates.
    counts = Counter()
    for label in (0, 1):
        amplitudes = hadamard([int(v == label) for v in values])
        for idx, a in enumerate(amplitudes):
            counts[idx % data_size] += a * a
    law = {z: Fraction(w, size * size) for z, w in counts.items() if w}
    expected = Counter()
    for e, form in product(range(addresses), range(8)):
        weight = Fraction(1, 8 * addresses)
        if e >= m or form == 0:
            expected[0] += weight
            continue
        scope, bad = formula[e]
        row = (lift(form, scope) << 1) | (1 ^ parity(form & bad))
        expected[row] += weight / 2
        expected[0] += weight / 2
    assert dict(expected) == law
    for word in range(1 << n):
        shift = (word << 1) | 1
        loss = sum(local_row(word, scope) == bad for scope, bad in formula)
        coll = Fraction(sum(v == values[i ^ shift] for i, v in enumerate(values)), size)
        assert coll == 1 - Fraction(3*m + 4*loss, 8*addresses)
        assert coll == sum((-1)**parity(row & shift) * p for row, p in law.items())
    return len(values), len(law), 1 << n


def orbit_bound():
    # By a change of coordinates the exceptional shift can be taken to be zero.
    # For binary colorings, sum over all shifts of the mismatch counts.
    all_bits = 255
    cases = 0
    for left in range(256):
        for right in range(256):
            a, b = left.bit_count(), right.bit_count()
            total = a*(8-b) + (8-a)*b
            exceptional = ((left ^ right) & all_bits).bit_count()
            assert total - exceptional >= 3 * exceptional
            cases += 1
    # Arbitrary sample tables taking four output labels.
    for seed in range(256):
        left = [(x*x + seed*(x+1)) % 4 for x in range(8)]
        right = [((x ^ seed) + ((seed*x) >> 2)) % 4 for x in range(8)]
        defect = [sum(left[x] != right[x ^ s] for x in range(8)) for s in range(8)]
        for b in range(8):
            assert sum(defect) - defect[b] >= 3*defect[b]
    for bad in range(8):
        defects = [sum(parity(form & (word ^ bad)) != 1 for form in range(1, 8))
                   for word in range(8)]
        assert defects[bad] == 7 and sum(defects) - 7 == 21
    return cases


def affine(words):
    if not words:
        return True
    origin = next(iter(words))
    rows = {x ^ origin for x in words}
    return all(a ^ b in rows for a, b in product(rows, repeat=2))


def lists():
    count = 0
    for h in range(256):
        images = {}
        for shift in range(8):
            ref = sum(((h >> (i ^ shift)) & 1) << i for i in range(8))
            images.setdefault(ref, set()).add(shift)
        for x, y in product(images.values(), repeat=2):
            assert affine(x | y)
            count += 1
    for direction, bad in product(range(1, 8), range(8)):
        def table(x):
            return min(x, x ^ direction)
        labels = {table(x) for x in range(8)} - {table(bad)}
        allowed = set()
        for label in labels:
            ref = tuple(table(x ^ label) for x in range(8))
            allowed.update(s for s in range(8) if tuple(table(x ^ s) for x in range(8)) == ref)
        assert allowed == set(range(8)) - {bad, bad ^ direction}
        assert not affine(allowed)
    return count


def guarded_triangle():
    checks = 0
    for bad in range(8):
        for x in range(8):
            minima = []
            for t in range(8):
                loss = 0
                raw = 0
                for j in range(3):
                    wrong_literal = not ((x ^ bad) >> j & 1)
                    left, right = (t >> j) & 1, (t >> ((j+1) % 3)) & 1
                    parity_bad = (left ^ right) != int(j == 2)
                    loss += wrong_literal and parity_bad
                    raw += wrong_literal and parity_bad and left == 1
                minima.append(loss)
                if t == 0:
                    assert raw == 0
            assert min(minima) == (x == bad)
            checks += 1
    return checks


def local_mass_and_occupancy():
    # Integer masses vary from equal two-sided equations to protecting rows only.
    count = 0
    for key in range(48):
        delta_units = key % 8
        extra = [(key*(j+1) + j*j) % 5 if key % 3 else 0 for j in range(7)]
        masses = [(x, x + delta_units) for x in extra]
        r = sum(x+y for x, y in masses)
        if r == 0:
            continue
        if 14*delta_units >= r:
            assert all(14*y >= r for _, y in masses)
        else:
            assert any(28*x >= r and 28*y >= r for x, y in masses)
        # Fourier inversion of the cross-layer character values.
        for bad in range(8):
            collisions = [sum((y-x)*(1 if parity((bad ^ s) & u) else -1)
                              for u, (x, y) in enumerate(masses, start=1))
                          for s in range(8)]
            assert len(set(collisions[s] for s in range(8) if s != bad)) == 1
            assert collisions[bad ^ 1] - collisions[bad] == 8*delta_units
            count += 1
    controls = 0
    for k in range(3, 13):
        def h(q):
            return sum(max(0, i-2)*comb(k, i)*q**i*(1-q)**(k-i) for i in range(k+1))
        for a, b in product(range(9), repeat=2):
            if a+b > 8:
                continue
            probs = [Fraction(a, 8), Fraction(b, 8), Fraction(8-a-b, 8)]
            assert sum(h(q) for q in probs) >= 3*h(Fraction(1, 3))
            controls += 1
    return count, controls


def survivor_checks():
    # Exact linear-system success law on independent printed clauses.  A local
    # survivor is a bitset of admissible 3-bit shifts in forbidden-row coordinates.
    masks = [sum((parity(s & u) == 1) << s for s in range(8)) for u in range(1, 8)]
    assert all(masks[u - 1] & masks[v - 1] & masks[(u ^ v) - 1] == 0
               for u, v in combinations(range(1, 8), 2))
    m = 2
    rows = Counter({(255, 255): 1})
    best = Fraction(0)
    for t in range(21):
        den = (16*m)**t
        mass = sum(rows.values())
        assert mass <= den
        success = sum(Fraction(weight, den) * Fraction((a & 254).bit_count(), a.bit_count())
                      * Fraction((b & 254).bit_count(), b.bit_count())
                      for (a, b), weight in rows.items())
        best = max(best, success)
        if t == 0:
            assert success == Fraction(49, 64)
        if t == 3:
            # A contradiction needs three nonzero forms in one clause when t=3.
            assert Fraction(den-mass, den) == Fraction(42*m, den)
        newer = Counter()
        for (a, b), weight in rows.items():
            newer[a, b] += weight * 9*m
            for mask in masks:
                if a & mask:
                    newer[a & mask, b] += weight
                if b & mask:
                    newer[a, b & mask] += weight
        rows = newer
    return best


if __name__ == "__main__":
    inputs, rows, words = fingerprint_checks()
    print(f"Exact transform: {inputs} inputs, {rows} projected rows, {words} word collisions")
    print(f"Local distortion: {orbit_bound()} binary table pairs and 2048 multivalued comparisons")
    print(f"Local lists: {lists()} two-reference unions, 56 three-reference quotient controls")
    print(f"Guarded parity triangle: {guarded_triangle()} raw sign/word optima")
    print("Local Fourier contrasts and occupancy comparisons:", *local_mass_and_occupancy())
    print(f"Lazy Fourier row process, two independent clauses, 21 row budgets, best perfect-word rate {float(survivor_checks()):.6f}")
