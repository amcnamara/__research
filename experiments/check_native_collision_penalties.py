"""Contract signed collision gadgets and both five-row native printers exactly."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm, prod

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from flat_literal_corners_on_matching_gates import flat_guarded_cnf
from native_collision_penalties import NativeCollisionPenalties, guarded_collision_source, parity_orbit
from parity_scores_at_five_row_junctions import COLD, thermal_table


def bit(word, site):
    return word >> (site - 1) & 1


def true_count(row, word):
    return sum(bit(word, abs(literal)) ^ (literal < 0) for literal in row)


def weight(rows, word, table):
    return prod(table[true_count(row, word)] for row in rows)


def native_clause_tables():
    """Obtain fixed-anchor factors by summing every actual private word."""
    temperatures = (Fraction(1, 2), COLD)
    tables = {}
    inspected, minimizers = 0, {}
    for decorated in (False, True):
        row = (1, -2, 3)
        anchor, last, blocks = print_native([row], decorated)
        masks = literal_masks(blocks[0])
        observed = {t: {} for t in temperatures}
        for source, root in product(range(8), range(2)):
            fixed = source | (root << (anchor - 1))
            scores = [loss(masks, fixed | (rest << anchor))
                      for rest in range(1 << (last - anchor))]
            hist = Counter(scores)
            inspected += hist.total()
            truths = true_count(row, source)
            signs = tuple(bit(source, abs(v)) ^ (v < 0) for v in row)
            assert min(hist) == int(truths == 0)
            minimizers[decorated, root, signs] = scores.index(min(hist))
            for t in temperatures:
                value = sum(count * t**d for d, count in hist.items()) / 2
                assert observed[t].setdefault(truths, value) == value
        for t in temperatures:
            hs = tuple(observed[t][i] for i in range(4))
            assert hs == thermal_table(decorated, t)
            tables[decorated, t] = hs
    return tables, minimizers, inspected


def integer_table(hs):
    scale = lcm(*(x.denominator for x in hs))
    return tuple(int(scale * x) for x in hs), scale


def channel_weights(table, repeats):
    h0, h1, h2, h3 = table
    even = h0 * h2**3
    odd = h1**3 * h3
    good = odd**(2 * repeats) + even**(2 * repeats)
    bad = 2 * (odd * even)**repeats
    return good, bad


def orbit_controls(tables):
    tested = 0
    for parity in (0, 1):
        rows = tuple(parity_orbit((3, 1, 2), parity))
        assert len(set(rows)) == 4
        for word in range(8):
            good = word.bit_count() % 2 == parity
            assert sum(true_count(row, word) == 0 for row in rows) == int(not good)
            for hs in tables.values():
                h0, h1, h2, h3 = hs
                assert weight(rows, word, hs) == (h1**3 * h3 if good else h0 * h2**3)
                tested += 1
    return tested


def channel_controls(tables):
    counts = Counter()
    for left_sign, right_sign in product((1, -1), repeat=2):
        base = ((1, 2, 3 * left_sign), (5, -1, 4 * right_sign))
        for repeats in (1, 2):
            gadget = NativeCollisionPenalties(base, repeats, 2)
            w = gadget.reference
            printed = tuple(gadget.rows())
            assert printed[:2] == base and gadget.pairs == ((0, 1),)
            assert len(printed) == 2 + 24 * repeats + 8
            channels = tuple(gadget.channels())
            mediators = {v for _, _, v in channels}
            spectators = {gadget.variables - 1, gadget.variables}
            assert len(mediators) == len(channels) == 3
            assert min(mediators) > w and max(mediators) < min(spectators)
            for j, (scope, desired, mediator) in enumerate(channels):
                lo = 2 + j * 8 * repeats
                rows = printed[lo:lo + 8 * repeats]
                assert all(mediator in map(abs, row) for row in rows)
                assert {abs(v) for row in rows for v in row} == {*scope, mediator}
                for bits in range(16):
                    word = sum(((bits >> k) & 1) << (v - 1) for k, v in enumerate(scope))
                    good = bits.bit_count() % 2 == desired
                    mass_histograms = []
                    for mid in (0, 1):
                        filled = word | (mid << (mediator - 1))
                        mass_histograms.append(Counter(true_count(row, filled) for row in rows))
                    minima = [hist[0] for hist in mass_histograms]
                    assert min(minima) == (0 if good else repeats)
                    assert minima.count(min(minima)) == (1 if good else 2)
                    for hs in tables.values():
                        scaled, _ = integer_table(hs)
                        observed = sum(prod(scaled[k]**n for k, n in hist.items())
                                       for hist in mass_histograms)
                        values = channel_weights(scaled, repeats)
                        assert observed == values[not good]
                        counts["channels"] += 1
            pins = printed[-8:]
            assert {abs(v) for row in pins for v in row} == {w, *spectators}
            for root, u, v in product((0, 1), repeat=3):
                word = (root << (w - 1)) | (u << (gadget.variables - 2)) | (v << (gadget.variables - 1))
                assert sum(true_count(row, word) == 0 for row in pins) == 2 * root
                for hs in tables.values():
                    h0, h1, h2, h3 = hs
                    pin = h0 * h1**2 * h2 if root else h1 * h2**2 * h3
                    assert weight(pins, word, hs) == pin**2
                    counts["references"] += 1
    return counts


def full_native_minimum(rows, raw, decorated, root, minimizers):
    anchor, last, blocks = print_native(rows, decorated)
    full = raw | (root << (anchor - 1))
    width = 13 if decorated else 10
    for j, row in enumerate(rows):
        truth = tuple(bit(raw, abs(v)) ^ (v < 0) for v in row)
        full |= minimizers[decorated, root, truth] << (anchor + j * width)
    assert full.bit_length() <= last
    masks = literal_masks(row for block in blocks for row in block)
    assert loss(masks, full) == sum(true_count(row, raw) == 0 for row in rows)
    return len(masks)


def complete_example(tables, minimizers):
    base = ((-3, 1, 2), (-2, 5, -4))
    repeats, pin_repeats = 2, 3
    gadget = NativeCollisionPenalties(base, repeats, pin_repeats)
    rows = tuple(gadget.rows())
    free = gadget.variables - gadget.reference
    counts = Counter()
    # For every source and reference, enumerate all three mediators and both
    # freely varying spectators. Cache histograms separately from temperatures.
    cases = []
    for original, root in product(range(32), range(2)):
        partial = original | (root << (gadget.reference - 1))
        errors = [true_count(row, original) % 2 == 0 for row in base]
        collision = all(e != root for e in errors)
        bad_channels = 1 + 2 * int(collision)
        expected = sum(true_count(row, original) == 0 for row in base) + repeats * bad_channels + pin_repeats * root
        histograms = Counter()
        for extra in range(1 << free):
            word = partial | (extra << gadget.reference)
            hist = Counter(true_count(row, word) for row in rows)
            histograms[tuple(hist[k] for k in range(4))] += 1
            counts["complete_words"] += 1
        supplied = gadget.extend_minimum(original, root)
        assert supplied & ((1 << gadget.reference) - 1) == partial
        assert sum(true_count(row, supplied) == 0 for row in rows) == expected
        assert min(hist[0] for hist in histograms) == expected
        assert sum(n for hist, n in histograms.items() if hist[0] == expected) == 4 * 2**bad_channels
        assert (expected <= repeats + len(base)) == (root == 0 and not collision)
        cases.append((original, root, bad_channels, histograms))
        if original in (0, 7, 19, 31):
            for decorated, anchor in product((False, True), (0, 1)):
                counts["printed_rows"] += full_native_minimum(rows, supplied, decorated, anchor, minimizers)
    for (decorated, t), hs in tables.items():
        h, scale = integer_table(hs)
        h0, h1, h2, h3 = h
        good, bad = channel_weights(h, repeats)
        pin = (h1 * h2**2 * h3, h0 * h1**2 * h2)
        if t == COLD:
            assert (bad << 490) < good and (pin[1] << 250) < pin[0]
        atoms = {}
        brute_total = formula_total = legal_mass = soft_legal = 0
        for original, root, bad_channels, histograms in cases:
            measured = 0
            for hist, n in histograms.items():
                if hist not in atoms:
                    atoms[hist] = prod(x**power for x, power in zip(h, hist))
                measured += n * atoms[hist]
            base_mass = weight(base, original, h)
            ref = 4 * pin[root]**pin_repeats
            expected = base_mass * ref * good**(3 - bad_channels) * bad**bad_channels
            assert measured == expected
            brute_total += measured
            formula_total += expected
            if root == 0 and bad_channels == 1:
                legal_mass += base_mass
                soft_legal += measured
            counts["projected_masses"] += 1
        assert 0 < soft_legal < brute_total
        assert soft_legal == legal_mass * 4 * pin[0]**pin_repeats * good**2 * bad
        # Each actual signed clause contributes 2 H and either free anchor
        # value has the same sum, as checked against the printed microscopic rows.
        native_scale = Fraction(1 << (len(rows) + 1), scale**len(rows))
        assert native_scale * brute_total == native_scale * formula_total
        if t == COLD:
            assert (brute_total - soft_legal) * (1 << 500) < brute_total
        counts["native_partitions"] += 1
    return counts


def guarded_example(clauses, expected_tags):
    source, marked, optimum, minimum = guarded_collision_source(clauses, 2, padding=1)
    lift, base_marked, valuation = flat_guarded_cnf(clauses, 2, 1)
    gates = len(lift.gates)
    assert gates == 10 and marked == base_marked
    assert (source.repetition, source.reference_repeats) == (11 * gates, 21 * gates)
    assert source.base == tuple(lift.signed_rows())
    raw_sites = 2 * lift.fibers
    assert source.reference == raw_sites + 1
    assert optimum & ((1 << raw_sites) - 1) == lift.raw_witness(valuation(0))
    packed = bytearray(optimum.to_bytes((source.variables + 7) // 8, "little"))

    def value(site):
        return (packed[(site - 1) // 8] >> ((site - 1) % 8)) & 1

    truths = [sum(value(abs(x)) ^ (x < 0) for x in row) for row in source.base]
    errors = tuple(i for i, truth in enumerate(truths) if truth % 2 == 0)
    assert errors == lift.matching(valuation(0)) and marked not in errors
    assert len({abs(v) for i in errors for v in source.base[i]}) == 3 * len(errors)
    assert truths.count(0) == 4 * gates and value(source.reference) == 0
    pair_loss = sum_loss = channels = 0
    for (a, b, c, d), parity, mediator in source.channels():
        left = value(a) ^ value(b) ^ value(mediator)
        right = value(c) ^ value(d) ^ value(mediator) ^ parity
        assert left == 0 and mediator == source.reference + channels + 1
        pair_loss += left + right
        sum_loss += left + right
        channels += 1
        if channels % 3 == 0:
            assert pair_loss == 1
            pair_loss = 0
    pairs = len(source.pairs)
    assert channels == 3 * pairs
    measured = truths.count(0) + source.repetition * sum_loss + source.reference_repeats * value(source.reference)
    assert measured == minimum == source.repetition * pairs + 4 * gates
    # Validate the designated base row independently on every feasible circuit
    # input. Its literals and names are identical at the augmented entry point.
    feasible = tagged = 0
    for free in range(16):
        vals = valuation(free)
        want_tag = free >> 3
        old_pass = all(true_count(row, free) > 0 for row in clauses)
        assert lift.values_ok(vals) == (free == 0 or bool(want_tag and old_pass))
        if lift.values_ok(vals):
            raw = lift.raw_witness(vals)
            assert (true_count(source.base[marked], raw) % 2 == 0) == bool(want_tag)
            assert (marked in lift.matching(vals)) == bool(want_tag)
            feasible += 1
            tagged += want_tag
    assert (feasible, tagged) == (expected_tags + 1, expected_tags)
    rows = len(source.base) + 8 * source.repetition * channels + 4 * source.reference_repeats
    return channels, minimum, rows, 19 * rows, 25 * rows


if __name__ == "__main__":
    tables, minimizers, inspected = native_clause_tables()
    orbits = orbit_controls(tables)
    local = channel_controls(tables)
    complete = complete_example(tables, minimizers)
    print(f"{inspected} private words on both printed anchors, {orbits} signed orbit masses, "
          f"{local['channels']} four-site channel sums and {local['references']} reference factors.")
    print(f"{complete['complete_words']} complete raw words, {complete['projected_masses']} fixed-word masses, "
          f"{complete['native_partitions']} native partitions and {complete['printed_rows']} literal minimum rows.")
    yes = guarded_example(((1,), (-2,)), 2)
    no = guarded_example(((1,), (-1,)), 0)
    assert yes == no
    print(f"Equal-size guarded YES and NO each verified {yes[0]} channels and optimum {yes[1]}; "
          f"{yes[2]} ordinary clauses, {yes[3]} bare printed rows, {yes[4]} decorated printed rows.")
