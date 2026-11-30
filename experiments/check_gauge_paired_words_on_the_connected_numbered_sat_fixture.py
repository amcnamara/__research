"""Reparse both blinded connected packets and literally score words in both sign frames."""

from collections import Counter, defaultdict
from random import Random
from typing import NamedTuple

from canonical_literal_frames_on_numbered_sat_separators import (
    anchor_signs, canonical_cut_word, representative, switch_clauses, switch_word, unsigned_order,
)
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from exterior_pair_waves_before_pivot_repair import role_rows
from measured_cuts_on_the_numbered_folded_sat_quotient import fit_measured_cuts, numbered_cut_word
from replaying_cut_orientations_on_the_numbered_folded_quotient import audit_numbered_cut, bank_counts
from shared_quantum_phases import homogeneous_kernel, linear_combination
from weak_starts_from_the_signed_pivot_pair_quotient import (
    received_pivot_quotient, score_native_orientations, signed_type_counts,
)


class Packet(NamedTuple):
    rows: tuple
    decorated: bool
    mapping: dict
    checks: object
    records: list
    coordinates: dict

    def physical_coordinates(self):
        result = {}
        for v in self.checks.sampler.names:
            group, phase = self.coordinates[v]
            image = self.mapping[v]
            result[abs(image)] = group, phase ^ (image < 0)
        return result


def literal_costs(printed, words):
    return tuple(literal_score(printed, word) for word in words)


def verify_quotient(base, changed, flip, fits):
    first, second = base.physical_coordinates(), changed.physical_coordinates()
    assert first.keys() == second.keys()
    translation = {}
    for v, (old, sign) in first.items():
        new, other_sign = second[v]
        pair = new, sign ^ other_sign ^ (v in flip)
        assert translation.setdefault(old, pair) == pair
    assert len({v for v, _ in translation.values()}) == len(translation)
    assert {frozenset(translation[t][0] for t in part) for part in fits[0].pieces} == set(fits[1].pieces)
    for all_pairs in (False, True):
        def counts(packet):
            if all_pairs:
                return bank_counts(role_rows(packet.rows), packet.coordinates, True)
            return signed_type_counts(packet.coordinates, packet.records)
        transformed = defaultdict(Counter)
        for scope, weights in counts(base).items():
            labels = [translation[t] for t in scope]
            names = tuple(sorted(t for t, _ in labels))
            offset = sum(s for _, s in labels) % 2
            for bit, weight in weights.items():
                transformed[names][bit ^ offset] += weight
        assert transformed == counts(changed)
    return len(translation)


def rescore_exterior(printed, packet, physical_word):
    exterior = {v: physical_word[abs(packet.mapping[v])] ^ (packet.mapping[v] < 0)
                for v in packet.checks.sampler.names}
    measured = sum(packet.checks.profile(exterior).values())
    costs, words = score_native_orientations(printed, packet.rows, packet.decorated,
                                             packet.mapping, packet.checks, exterior)
    assert literal_costs(printed, words) == costs
    return measured, costs


def invisible_gauge_check(printed, base, base_fit, base_words):
    coordinates = base.physical_coordinates()
    names = sorted(coordinates)
    position = {coordinates[v][0]: i for i, v in enumerate(names)}
    assert len(position) == len(names)  # One physical site per type on this fixture.
    stars = role_rows(base.rows)
    for all_pairs, expected in ((True, (703, 61)), (False, (48, 95))):
        counts = bank_counts(stars, base.coordinates, all_pairs)
        masks = sorted(sum(1 << position[t] for t in scope) for scope in counts)
        basis = homogeneous_kernel(len(names), masks)
        assert (len(masks), len(basis)) == expected
        if all_pairs:
            continue
        bits = linear_combination(basis, Random(9).getrandbits(len(basis)))
        assert all((bits & mask).bit_count() % 2 == 0 for mask in masks)
        flip = {v for i, v in enumerate(names) if (bits >> i) & 1}
        assert len(flip) == 74
        switched = switch_clauses(printed, flip)
        packet = Packet(*received_pivot_quotient(switched))
        assert packet.records == base.records and packet.coordinates == base.coordinates
        assert bank_counts(role_rows(packet.rows), packet.coordinates, False) == counts
        fit, costs, words = numbered_cut_word(switched)
        assert fit == base_fit and costs == literal_costs(switched, words) == (144, 144)
        assert all(all(old[v] == new[v] for v in names) for old, new in zip(base_words, words))
        assert literal_costs(switched, [switch_word(w, flip) for w in base_words]) == (52, 52)


def complete_banks(printed, pivot_count):
    receipts = []

    def build(counts):
        assert sum(weights.total() for weights in counts.values()) == 225 * pivot_count
        fit = fit_measured_cuts(counts, 3 * (pivot_count.bit_length() - 1))
        receipts.append(fit)
        return fit.pieces, fit.word

    audit, missed, completions, size = audit_numbered_cut(printed, build, all_pairs=True)
    (fit,) = receipts
    assert (len(fit.pieces), fit.internal_loss, fit.cut_weight, fit.excluded_weight) == (31, 0, 10800, 0)
    assert audit.loss == missed == 120 and size == 1440
    words = tuple(word for word, _ in completions)
    costs = tuple(cost for _, cost in completions)
    assert literal_costs(printed, words) == costs
    return fit.measured_loss, words, costs


def paired_check(printed):
    # The gauge and the replay use only recovered names. The source fixture is out of scope here.
    names = sorted(anchor_signs(printed))
    original = unsigned_order(printed, names)
    rng = Random(7413)
    flip = frozenset(v for v in names if rng.getrandbits(1))
    switched = switch_clauses(original, flip)
    # Disturb both clause and literal presentation before the independent read.
    scrambled = tuple(tuple(reversed(row)) for row in reversed(switched))
    changed = unsigned_order(scrambled, anchor_signs(scrambled))
    assert changed == switched
    assert all(tuple(map(abs, a)) == tuple(map(abs, b)) for a, b in zip(original, changed, strict=True))
    packets = tuple(Packet(*received_pivot_quotient(p)) for p in (original, changed))
    refits = tuple(numbered_cut_word(p) for p in (original, changed))
    fits = tuple(result[0] for result in refits)
    types = verify_quotient(*packets, flip, fits)
    for packet, fit in zip(packets, fits):
        counts = signed_type_counts(packet.coordinates, packet.records)
        crossing = sum(w.total() for scope, w in counts.items()
                       if not any(part.issuperset(scope) for part in fit.pieces))
        assert (crossing, len(fit.pieces), fit.internal_loss, fit.cut_weight,
                fit.excluded_weight, fit.certificate) == (38, 6, 0, 38, 0, 38)
    assert tuple(f.measured_loss for f in fits) == (2, 3)
    for p, (_, costs, words), expected in zip((original, changed), refits, (52, 148)):
        assert literal_costs(p, words) == costs == (expected, expected)
    base_words = refits[0][2]
    carried = tuple(switch_word(w, flip) for w in base_words)
    assert literal_costs(changed, carried) == (52, 52)
    carried_result = rescore_exterior(changed, packets[1], carried[0])
    stale_result = rescore_exterior(changed, packets[1], base_words[0])
    assert carried_result == (2, (52, 52)) and stale_result == (26, (136, 136))
    assert literal_costs(changed, base_words) == (384, 384)
    assert len(names) == types == 135 and len(flip) == 66
    assert all(len(packet.records) == 48 and len(packet.rows) == 1440 for packet in packets)
    invisible_gauge_check(original, packets[0], fits[0], base_words)

    preorientation = []
    for p, packet in zip((original, changed), packets):
        first, _, full_costs = complete_banks(p, len(packet.records))
        preorientation.append(first)
        assert full_costs == (4, 4)
    assert preorientation == [824, 240]

    # Either frame can be chosen in advance. Each independent full physical result is equivariant.
    for seed, marks, cost in ((None, 0, 240), (0, 2, 36)):
        first, f0 = representative(original, seed)
        second, f1 = representative(scrambled, seed)
        assert first == second and f0 ^ f1 == flip
        outputs = [canonical_cut_word(p, seed) for p in (original, scrambled)]
        assert all(f.measured_loss == marks and c == (cost, cost) for f, c, _ in outputs)
        assert all(literal_costs(p, r[2]) == r[1] for p, r in zip((original, changed), outputs))
        assert tuple(switch_word(w, flip) for w in outputs[0][2]) == outputs[1][2]
        if seed is None:
            answers = []
            for normalized, frame, p in ((first, f0, original), (second, f1, changed)):
                _, words, native = complete_banks(normalized, 48)
                lifted = tuple(switch_word(w, frame) for w in words)
                assert literal_costs(p, lifted) == native == (0, 0)
                answers.append(lifted)
            assert tuple(switch_word(w, flip) for w in answers[0]) == answers[1]
    return len(original), stale_result[0], literal_costs(changed, base_words)


if __name__ == "__main__":
    inventory = path_inventory(2, heavy=3, seed=7411, opposed=True)
    source = numbered_rows(inventory, 4)
    for decorated in (False, True):
        clauses = [row for block in print_native(source, decorated)[2] for row in block]
        Random(193).shuffle(clauses)
        size, stale_marks, old_cost = paired_check(clauses)
        print(f"{size} clauses, charged cut 38/48, transported 52/52, stale {stale_marks}/48 "
              f"and 136/136 after completion ({old_cost} with old helpers), raw refit 148/148; "
              "invisible gauge 2/48 and 144/144; all banks 120/10800 and 4/4, canonical all banks 0/0")
