"""Check literal edge tests, cycle weights, both physical prints and their gap."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from parity_scores_at_five_row_junctions import COLD, thermal_table
from sparse_signed_clauses_for_regular_completion_loss import (
    WireColors, clause_polynomial, cycle_weight, local_rings, native_activities, sample_mismatches,
)
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def integer_word(bits):
    return sum(1 << (i-1) for i, b in bits.items() if b)


def source_loss(rows, bits):
    return sum(not any(bits[abs(v)] ^ (v < 0) for v in row) for row in rows)


def settings_for(wires, mask):
    return {name: (mask >> (i-1)) & 1 for name, i in wires.mode_names.items()}


def cycle_controls():
    rng = Random(348)
    counts = samples = 0
    for length in range(2, 11):
        for parity in (0, 1):
            hist = Counter()
            for word in product((0, 1), repeat=length):
                errors = sum(a ^ b ^ (parity and i == 0)
                             for i, (a, b) in enumerate(zip(word, word[1:]+word[:1])))
                hist[errors] += 1
                counts += 1
            assert hist == {j: 2*comb(length, j) for j in range(parity, length+1, 2)}
            for y in (F(0), F(1, 5), F(1), F(3, 2), F(1, 1 << 256)):
                assert cycle_weight(length, parity, y) == sum(n*y**k for k, n in hist.items())
                if y or not parity:
                    for _ in range(3):
                        errors = sample_mismatches(length, parity, y, rng)
                        assert len(errors) == length and sum(errors) % 2 == parity
                        assert y or sum(errors) == 0
                        samples += 1
    return counts, samples


def routed_controls():
    rng = Random(9271)
    modes = raw_rows = wires_seen = 0
    one = ((1, -2, 3),)
    fixtures = (one, ((1, -2, 3), (-1, 3, 2)),
                ((9, -13, 40), (-9, 40, -13), (9, 11, 13)))
    score_at_one_third = []
    for rows in fixtures:
        w = WireColors(rows)
        s = len(rows)
        occurrences = Counter(abs(v) for row in w.rows for v in row)
        assert all(len(set(map(abs, row))) == len(row) == 3 for row in w.rows)
        assert len(w.rows) == 96*s and w.sites == len(w.mode_names) + 24*s
        assert all(occurrences[v] == 8 for v in range(len(w.mode_names)+1, w.sites+1))
        masks = range(1 << len(w.mode_names)) if s < 3 else range(0, 1 << len(w.mode_names), 19)
        for mask in masks:
            settings = settings_for(w, mask)
            optimum = w.color_word(settings)
            old = {k[1]: x for k, x in settings.items() if k[0] == "variable"}
            routes = sum(not w.graph.clause_passes(g, settings) for g in range(s))
            assert routes >= source_loss(rows, old)
            ea, _ = w.error_counts(optimum)
            assert ea == source_loss(w.rows, optimum) == 2*routes
            cycles = w.rings(settings)
            assert sum(len(edges) for _, edges in cycles) == 24*s
            local = Counter()
            for g, row in enumerate(rows):
                truth = tuple(old[abs(v)] ^ (v < 0) for v in row)
                mergers = tuple(settings["merge", g, j] for j in range(3))
                local.update(local_rings(truth, mergers))
            assert local == Counter((len(edges), parity) for parity, edges in cycles)
            wires_seen += 24*s
            if rows == one and mask < 2:
                score_at_one_third.append(w.raw_partition(settings, F(1,3)))
                assert ea == 2
            for _ in range(2):
                word = {v: (optimum[v] if v <= len(w.mode_names) else rng.randrange(2))
                        for v in optimum}
                direct, _ = w.error_counts(word)
                assert direct == source_loss(w.rows, word) >= ea
            best = w.color_word(w.graph.best_settings(old))
            assert source_loss(w.rows, best) == 2*source_loss(rows, old)
            raw_rows += 4*len(w.rows)
            modes += 1
    assert score_at_one_third == [F(35031246438400, 31381059609), F(31152354099200, 31381059609)]
    return modes, raw_rows, wires_seen


def thermal_controls():
    rng = Random(759)
    atoms = paired = 0
    for decorated in (False, True):
        _, last, printed = print_native([(1, 2, 3)], decorated)
        masks = literal_masks(printed[0])
        hists = {}
        for truth, anchor in product(range(8), range(2)):
            hist = Counter(loss(masks, truth | (anchor << 3) | (tail << 4))
                           for tail in range(1 << (last-4)))
            hists[truth, anchor] = hist
            atoms += sum(hist.values())
        for t in (F(0), F(1, 3), F(1, 2), F(7, 8), F(1), COLD):
            hs = thermal_table(decorated, t)
            for (truth, _), hist in hists.items():
                assert sum(n*t**j for j, n in hist.items()) == 2*hs[truth.bit_count()]
            active, idle = native_activities(decorated, t)
            if decorated:
                assert idle == 1
            if t == COLD:
                assert F(1, 1 << 253) < active < F(1, 1 << 252)
                assert F(4, 5) < idle <= 1
                assert decorated or F(13,16) < idle < F(5,6)
            w = WireColors([(-1, 2, -3)])
            for _ in range(8):
                bits = {v: rng.randrange(2) for v in range(1, w.sites+1)}
                ea, ei = w.error_counts(bits)
                counts = Counter(sum(bits[abs(v)] ^ (v < 0) for v in row) for row in w.rows)
                direct = prod(hs[j]**n for j, n in counts.items())
                base = (hs[1]**2 * hs[2]**2)**24
                assert direct == base * active**ea * idle**ei
                paired += len(w.rows)
    return atoms, paired


def local_projection():
    cells = 0
    for truth, second in zip(product((0, 1), repeat=3),
                             (8448, 13312, 10240, 11520, 7936, 9984, 8448, 9472), strict=True):
        coefficients = clause_polynomial(truth)
        assert sum(coefficients) == 1 << 27 and not any(coefficients[1::2])
        assert coefficients[0] == 64*any(truth) and coefficients[2] == second
        for y in (F(0), F(1, 7), F(1, 2), F(1)):
            cell = WireColors([(1, -2, -3)])
            settings = {("variable", i+1): b ^ (i != 0) for i, b in enumerate(truth)}
            weights = []
            for mergers in product((0, 1), repeat=3):
                config = settings | {("merge", 0, j): b for j, b in enumerate(mergers)}
                weights.append(cell.raw_partition(config, y))
            assert sum(weights) == sum(a*y**j for j, a in enumerate(coefficients))
            cells += len(weights)
    # Count the bare inactive mismatches across all zero-loss merge/color orientations.
    coupled = []
    for s in (1, 2):
        w = WireColors([(1, 2, 3)]*s)
        hist = Counter()
        for mergers in product((0, 1), repeat=3*s):
            settings = {("variable", i): 1 for i in (1, 2, 3)}
            settings.update({("merge", g, j): mergers[3*g+j] for g in range(s) for j in range(3)})
            rings = w.rings(settings)
            if any(parity for parity, _ in rings):
                continue
            base = w.color_word(settings)
            for orientations in product((0, 1), repeat=len(rings)):
                bits = base.copy()
                for flip, (_, edges) in zip(orientations, rings, strict=True):
                    if flip:
                        for u, _, _ in edges:
                            bits[u] ^= 1
                ea, ei = w.error_counts(bits)
                assert ea == 0
                hist[ei] += 1
        coupled.append(hist)
    assert coupled == [{12:64}, {20:1024, 24:2048, 28:1024}]
    return cells, tuple(dict(sorted(h.items())) for h in coupled)


def physical_controls():
    rng = Random(7235)
    signed = ((1,-2,3),)
    impossible = tuple(tuple((-1 if mask >> i & 1 else 1)*(i+1) for i in range(3))
                       for mask in range(8))
    checked = controls = full_draws = 0
    for original in (signed, impossible):
        w = WireColors(original)
        modes = [settings_for(w, j) for j in range(64)] if original == signed else [
            w.graph.best_settings({i+1: (j >> i) & 1 for i in range(3)}) for j in range(8)]
        for decorated in (False, True):
            anchor_id, last, printed = print_native(w.rows, decorated)
            masks = [literal_masks(block) for block in printed]
            for i, settings in enumerate(modes):
                bits = w.color_word(settings)
                if i % 5 == 0 and original == signed:
                    for v in range(len(w.mode_names)+1, w.sites+1):
                        bits[v] = rng.randrange(2)
                raw = source_loss(w.rows, bits)
                assert raw == w.error_counts(bits)[0]
                if original == impossible:
                    assert raw == 2
                for root in (0, 1):
                    word = lift_word(w.rows, integer_word(bits), decorated, root, False)
                    assert (word >> (anchor_id-1)) & 1 == root and word.bit_length() <= last
                    assert sum(loss(block, word) for block in masks) == raw
                    checked += sum(map(len, masks))
                    controls += 1
            if decorated and original == signed:
                for t, root in product((COLD, F(1,3), F(1)), (0, 1)):
                    settings = modes[rng.randrange(len(modes))]
                    sample = w.decorated_draw(settings, t, rng, anchor=root)
                    assert set(sample) == set(range(1, last+1)) and sample[anchor_id] == root
                    assert all(sample[v] == settings[name] for name, v in w.mode_names.items())
                    sampled_word = integer_word(sample)
                    errors = sum(loss(block, sampled_word) for block in masks)
                    assert errors >= source_loss(w.rows, sample)
                    checked += sum(map(len, masks))
                    full_draws += 1
            if decorated:
                for root, t in product((0, 1), (F(1, 3), COLD)):
                    original_bits = {1: root, 2: 1, 3: 0}
                    sample = w.decorated_draw_given_original(original_bits, t, rng, anchor=root)
                    assert sample[anchor_id] == root and set(sample) == set(range(1, last+1))
                    assert all(sample[w.mode_names["variable", i]] == b for i, b in original_bits.items())
                    sampled_word = integer_word(sample)
                    assert sum(loss(block, sampled_word) for block in masks) >= 2*source_loss(original, original_bits)
                    checked += sum(map(len, masks))
                    full_draws += 1
    return controls, full_draws, checked


if __name__ == "__main__":
    print("cycle words, parity-conditioned samples", cycle_controls())
    print("switch modes, raw clauses, contracted wires", routed_controls())
    print("literal block atoms, paired thermal rows", thermal_controls())
    print("one-clause contractions, bare inactive histograms", local_projection())
    print("full optimizers, complete conditioned draws, native rows", physical_controls())
    assert F(5,4)**3 < 2 and F(252)*3/16 - 30 - 8 == F(37,4)
    assert 133 < 256 and 209*(1 << 21) < (1 << 504)
    assert 2**21 * F(1, 1 << 504) < 1
    assert (1 + F(209, 1 << 504))**2 < 2 and F(496)*3/32 - 3 - F(1,2) == 43
    print("certified native partition separations in bits per original clause", F(37,4), 43)
