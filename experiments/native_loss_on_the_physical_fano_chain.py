"""Equal-loss Fano fillings in the native law and in the literal positive ring."""

from fractions import Fraction
from itertools import product
from random import Random

from clamped_raw_word_gap import gate_violations
from gram_on_a_linear_nae_core import MATCHINGS, source, stretch
from interior_selector_marginal import A, IDENTITY, W, bridge, mul, power, private


BITS = (0, 1)


def native_checks():
    equal = (5, 6, 0, 4, 0, 0, 1)
    mixed = (0, 10, 5, 0, 1, 0, 0)
    count = 0
    for ports in product(BITS, repeat=3):
        coefficients = [0]*7
        for exterior in product(BITS, repeat=4):
            loss = sum(port == exterior[i] == exterior[j]
                       for port, matching in zip(ports, MATCHINGS) for i, j in matching)
            coefficients[loss] += 1
            count += 1
        assert tuple(coefficients) == (equal if len(set(ports)) == 1 else mixed)
    return count


def violation_word(rows, word):
    flags = []
    for row in rows:
        literals = [word[abs(v)] ^ int(v < 0) for v in row]
        flags.extend((int(not any(literals)), int(all(literals))))
    return bytes(flags)


def layout_checks():
    local, packets = source()
    ports, private_sites = packets[12]  # three copies of z on one core edge
    measured, *companions = private_sites
    donors = [v for _, exterior in packets if exterior != private_sites for v in exterior][:32]
    assert len(set((*ports, *private_sites, *donors))) == 39
    touching = [row for row in local if measured in row]
    assert len(touching) == 3
    assert {row[0] for row in touching} == set(ports)
    assert all(row[1] == measured and row[2] in companions for row in touching)
    assert all(sum(d in map(abs, row) for row in local) == 3 for d in companions+donors)
    assert all(sum(p in map(abs, row) for row in local) == 13 for p in ports)
    rng = Random(371901)
    flips = 0
    for blocks in (1, 3, 7):
        rows = stretch(local, blocks)
        record = {}
        selected = []
        for block in range(blocks):
            labels = {}
            for template, emitted in zip(local, rows[228*block:228*(block+1)]):
                for before, after in zip(template, emitted):
                    assert (before < 0) == (after < 0)
                    assert labels.setdefault(abs(before), abs(after)) == abs(after)
            pins = {labels[p]: 0 for p in (*ports, *donors)}
            pins.update({labels[v]: 1 for v in companions})
            assert not (set(record) & set(pins)) and labels[measured] not in pins
            selected.append(labels[measured])
            record.update(pins)
        assert len(set(selected)) == blocks and not set(selected).intersection(record)
        for _ in range(3):
            word = {i: rng.randrange(2) for i in range(1, 137*blocks+2)}
            word.update(record)
            flags = violation_word(rows, word)
            for values in product(BITS, repeat=blocks):
                word.update(zip(selected, values))
                assert violation_word(rows, word) == flags
                flips += 1
    return flips


def pair_mass(t, free, selectors):
    mass = 1
    for sign, selector in enumerate(selectors):
        truths = (sign, free ^ sign, 1 ^ sign)
        mass *= sum(t**gate_violations(selector, truths, gate) for gate in BITS)
    return mass


def scalar_checks():
    count = 0
    for t in (Fraction(1, 7), Fraction(2, 9), Fraction(4, 5)):
        for selectors in product(BITS, repeat=6):
            for pin in BITS:
                weights = []
                for free in BITS:
                    weight = t**((1-pin)*free)
                    for i in range(3):
                        weight *= pair_mass(t, free, selectors[2*i:2*i+2])
                    weights.append(weight)
                expected = ((1+t)/(1+t*t))**3/t**(1-pin)
                assert weights[0]/weights[1] == expected > 1
                count += 1
    return count


def controls(selector, first, second, third, gate):
    guard = tuple(int((selector, 1-first, gate) != (x, y, 1-x*y))
                  for x, y in product(BITS, repeat=2))
    return (*guard, int(bool(not gate or second or third)))


def physical_checks(repetitions, spacer):
    letters = [mul(private(value), bridge(spacer)) for value in BITS]
    run = power(letters[1], repetitions)
    units = [mul(power(m, repetitions), run) for m in letters]
    packet = {}
    for free, sign, selector in product(BITS, repeat=3):
        gate_matrices = []
        for gate in BITS:
            result = IDENTITY
            for c in controls(selector, sign, free ^ sign, 1 ^ sign, gate):
                result = mul(result, units[c])
            gate_matrices.append(result)
        packet[free, sign, selector] = [[sum(m[i][j] for m in gate_matrices)
                                         for j in range(3)] for i in range(3)]
    # Keep the three terminal indices on both ends. Any nonnegative exterior
    # closure can be attached, including its exceptional connector.
    tables = {(free, pin, ()): mul(run, units[int(bool(pin or not free))])
              for free, pin in product(BITS, repeat=2)}
    for position, sign in enumerate((0, 1)*3):
        tables = {(free, pin, prefix+(s,)): mul(value, packet[free, sign, s])
                  for (free, pin, prefix), value in tables.items() for s in BITS}
        assert all(len(prefix) == position+1 for _, _, prefix in tables)

    lam = Fraction(15*A+3, 15*A+5)**repetitions
    floor = 1+lam*(1-lam)/4  # small-body control, where lambda is close to one
    least = None
    comparisons = 0
    for pin in BITS:
        for selectors in product(BITS, repeat=6):
            zero, one = [tables[free, pin, selectors] for free in BITS]
            for i, j in product(range(3), repeat=2):
                assert zero[i][j]*floor.denominator > one[i][j]*floor.numerator
                if least is None or zero[i][j]*least[1] < one[i][j]*least[0]:
                    least = zero[i][j], one[i][j]
                comparisons += 1
    return comparisons, float(Fraction(*least))


def strength_checks():
    # The body threshold and projector-error comparison use integer powers.
    a = 180000
    assert (15*A+3)**a << 96 <= (15*A+5)**a
    for length in (3, 4, 11, 96, a):
        assert 4*4608*2**length <= 500**length
    bounds = 0
    for spacer in (1, 2, 4, 8):
        s = Fraction(1, W**spacer)
        assert 5*(W-s) > 5000 and (W-s)/(5*(W-s)+6*s) > Fraction(1, 6)
        assert 6*s/(5*(W-s)) < Fraction(1, 500)
        bounds += 3
    return bounds


if __name__ == "__main__":
    print(f"Checked {native_checks()} native packet fillings and {layout_checks()} complete flag-vector controls.")
    print(f"Compared {scalar_checks()} scalar physical odds at every gate and pin selector setting.")
    for a, k in ((1, 1), (2, 1), (2, 2), (3, 2)):
        count, floor = physical_checks(a, k)
        print(f"a={a}, K={k}: {count:,} literal boundary-entry odds exceed one, minimum {floor:.12f}.")
    print(f"Verified {strength_checks()} rational spectral bounds and the projector error at 180,000 body repetitions.")
