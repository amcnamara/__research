"""Check the quotient slice certificate, a correlated minimum and a nonlinear common-table function."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from odd_right_labels_for_conditioned_folded_sat_queries import odd_representation
from odd_sat_prices_on_multiply_signed_scopes import LOG_THREE_LO
from optimized_pivot_prices_for_odd_sat_characters import ALPHA_HI, EXPONENT_STEP, FIRST_EXPONENT, LEVELS, reference_price


def parity(bits):
    return bits.bit_count() % 2


def null_relations(columns):
    pivots, null = {}, []
    for i, value in enumerate(columns):
        word = 1 << i
        while value:
            key = value.bit_length()-1
            if key not in pivots:
                pivots[key] = value, word
                break
            entry, change = pivots[key]
            value ^= entry
            word ^= change
        if not value:
            null.append(word)
    return null


def all_quotients():
    cases = 0
    for hole, displacement in product(range(8), range(1, 8)):
        allowed = set(range(8))-{hole, hole ^ displacement}
        conjugate = {min(v ^ hole, v ^ hole ^ displacement) for v in allowed}
        assert len(conjugate) == 3
        for coset in conjugate:
            affine = []
            for functional in range(8):
                # At the zero coset the chosen affine indicator has value one.
                if parity(functional & displacement):
                    continue
                if all((1 ^ parity(functional & (v ^ hole))) == (min(v ^ hole, v ^ hole ^ displacement) == coset)
                       for v in allowed):
                    affine.append(functional)
            assert len(affine) == 1
            cases += 1
    return cases


def correlated_sets():
    displacements = (1, 7)
    allowed = [sorted(set(range(8))-{0, d}) for d in displacements]
    points = list(product(*allowed))
    columns = []
    for x, y in points:
        axes = 1 | (x << 1), 1 | (y << 1)
        columns.append(sum(int(bool(axes[0] & (1 << i)) and bool(axes[1] & (1 << j))) << (4*i+j)
                           for i, j in product(range(4), repeat=2)))
    kernel = null_relations(columns)
    assert len(kernel) == 20
    cells = {}
    for i, (x, y) in enumerate(points):
        cell = min(x, x ^ displacements[0]), min(y, y ^ displacements[1])
        cells[cell] = cells.get(cell, 0) | (1 << i)
    chosen = [odd_representation(a, 0) for a in allowed]
    base = sum(1 << points.index(p) for p in product(*chosen))
    assert len(cells) == 9 and all(parity(base & c) for c in cells.values())
    assert all(not parity(v & c) for v in kernel for c in cells.values())
    assert all(parity(base & sum(1 << i for i, col in enumerate(columns) if col & (1 << j))) == (j == 0)
               for j in range(16))
    weights = Counter()
    correlated = 0
    word = base
    for step in range(1 << len(kernel)):
        if step:
            word ^= kernel[(step & -step).bit_length()-1]
        weight = word.bit_count()
        weights[weight] += 1
        if weight == 9:
            labels = [p for j, p in enumerate(points) if word & (1 << j)]
            if len(set(x for x, _ in labels))*len(set(y for _, y in labels)) > 9:
                correlated += 1
    assert min(weights) == 9 and correlated
    rng = Random(883713)
    highest = F()
    for _ in range(512):
        labels = [rng.choice([p for j, p in enumerate(points) if c & (1 << j)]) for c in cells.values()]
        collisions = 0
        for j, k in product(range(3), repeat=2):
            count = Counter(((x >> j) & 1, (y >> k) & 1) for x, y in labels)
            collisions += sum(n*n for n in count.values())
        highest = max(highest, F(collisions, 9*9**2))
    assert highest <= F(7, 9)**2
    return sum(weights.values()), weights[9], correlated, highest


def nonlinear_table():
    labels = list(range(2, 8))
    base = sum(1 << labels.index(v) for v in odd_representation(labels, 0))
    first, second = null_relations([1 | (v << 1) for v in labels])
    all_bits = (1 << len(labels))-1
    def bit(mask):
        return parity(base & mask) ^ (parity(first & mask) & parity(second & mask))
    values = [bit(mask) for mask in range(64)]
    assert all(values[m] ^ values[m ^ all_bits] == 1 for m in range(64))
    spectrum = {s: F(sum((-1)**(values[m] ^ parity(m & s)) for m in range(64)), 64)**2 for s in range(64)}
    spectrum = {s: w for s, w in spectrum.items() if w}
    assert set(spectrum) == {base, base ^ first, base ^ second, base ^ first ^ second}
    assert set(spectrum.values()) == {F(1, 4)} and all(s.bit_count() >= 3 for s in spectrum)
    atoms = 0
    agreement = [F(sum(not values[m] and not values[m ^ diff] for m in range(64)), 64) for diff in range(64)]
    for axis, table in product(range(3), range(4)):
        optional = sum(1 << i for i, y in enumerate(labels) if (table >> ((y >> axis) & 1)) & 1)
        forced = all_bits ^ optional
        assert all(values[m] ^ values[m ^ forced] == 1 ^ (table & 1) for m in range(64))
        slots = [i for i in range(6) if optional & (1 << i)]
        for rate in (F(1, 4), F(1, 8), F(1, 2**25)):
            observed = F()
            for flags in product((0, 1), repeat=len(slots)):
                noise = sum(b << i for b, i in zip(flags, slots))
                observed += rate**sum(flags)*(1-rate)**(len(slots)-sum(flags))*agreement[forced ^ noise]
                atoms += 1
            attenuated = sum(w*(1-2*rate)**((s & optional).bit_count()) for s, w in spectrum.items())
            assert observed == (1+(2*(table & 1)-1)*attenuated)/4
    return sorted((s.bit_count(), str(w)) for s, w in spectrum.items()), atoms


def price_separation():
    mean = 39_000_000_000
    low = 38_500_000_000
    last = FIRST_EXPONENT+EXPONENT_STEP*(LEVELS-1)
    assert LOG_THREE_LO*low-last > 100
    attenuation = F(mean, (mean-low)**2) + 8*F(7, 9)**200 + F(2, 2**100)
    assert attenuation < F(157, 10**9)
    epsilon = F(1, 2**40)
    h = 3*epsilon + 5*epsilon/(1-epsilon)
    saved = 60*(F(35, LEVELS))**20+F(60, 16)*F(1, 5)**20
    assert saved < F(1, 10**12)
    lower = (1-epsilon)*(reference_price(F())-F(15, 2)*attenuation-30*saved-915*h)
    assert lower > F(2817119, 10**6)
    # Supply the actual signed domain and all true masks for the reference upper bound.
    fixed_oracle = 30*F(101, 800)*((ALPHA_HI*F(mean, 2)+1)/EXPONENT_STEP+3)/LEVELS
    assert fixed_oracle + F(1, 10**8) < F(171, 100)
    return float(lower), float(fixed_oracle)


if __name__ == "__main__":
    print("Quotient affine coset indicators", all_quotients())
    print("All two-factor supports, minima, correlated minima, sampled squared-fiber upper", correlated_sets())
    print("Nonlinear squared Fourier weights, checked noise subsets", nonlinear_table())
    print("Native lower for the common function and compiler-domain fixed-pivot upper", price_separation())
