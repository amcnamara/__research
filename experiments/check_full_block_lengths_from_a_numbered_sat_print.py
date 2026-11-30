"""Invert the actual sizing function and score the signed word under alternative block lengths."""

from random import Random

from check_numbering_and_sibling_pairs_on_both_native_sat_printers import raw_formula, supported_section
from check_unconditioned_three_occurrence_native_sources import literal_score
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import DEGREE
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from numbering_and_sibling_pairs_on_both_native_sat_printers import (
    _sizing_lengths, full_block_quotients, record_source, registered_block_lengths,
)
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from repeated_star_parities_in_the_signed_socket_lift import independent_cloud_signatures, sizing
from shared_quantum_phases import homogeneous_kernel


def systematic_columns():
    accepted = rejected = 0
    for width in range(5):
        possible = range(1, 1 << width)
        for subset in range(1 << len(possible)):
            equations = [row for i, row in enumerate(possible) if subset >> i & 1]
            basis = homogeneous_kernel(width, equations)
            expected = [sum(((word >> i) & 1) << j for j, word in enumerate(basis))
                        for i in range(width)]
            try:
                columns = independent_cloud_signatures(width, equations)
            except ValueError:
                assert len(set(expected)) != len(basis)
                rejected += 1
            else:
                assert columns == expected and len(set(expected)) == len(basis)
                accepted += 1
    return accepted, rejected


def compare_small():
    checked = 0
    ambiguous = 0
    for degree, minimum in ((4, 28), (6, 48), (8, 328), (10, 1000)):
        for power in (4, 5):
            expected = {}
            for m in range(1, 45):
                initial = degree * ((max(minimum, (m+1)**power) + degree-1) // degree)
                for doubling in range(9):
                    length = initial << doubling
                    expected.setdefault(m*length, set()).add(length)
            for pivots, lengths in expected.items():
                actual = tuple(_sizing_lengths(pivots, degree, minimum, power))
                assert lengths.issubset(actual) and len(actual) == len(set(actual))
                assert len(actual) <= (pivots//degree).bit_length()
                for length in actual:
                    m = pivots // length
                    initial = degree * ((max(minimum, (m+1)**power) + degree-1) // degree)
                    multiplier, rem = divmod(length, initial)
                    assert not rem and multiplier.bit_count() == 1
                ambiguous += len(actual) > 1
                checked += 1
    return checked, ambiguous


def registered():
    checked = 0
    max_bits = 0
    for separated, power, base in (
            (False, 4, 2), (False, 4, 80), (False, 4, 2**100),
            (False, 6, 2**100), (True, 4, 88), (True, 4, 2**30)):
        for groups in (2, 120*base):
            length, _, _ = sizing(base, groups, separated=separated, replication_power=power)
            candidates = registered_block_lengths(base*length, separated=separated, replication_power=power)
            assert length in candidates and len(candidates) <= (base*length//DEGREE).bit_length()
            max_bits = max(max_bits, (base*length).bit_length())
            checked += 1
    return checked, max_bits


def received():
    rng = Random(88331)
    tests = []
    for omit in (True, False):
        frame, _, _ = supported_section(raw_formula(omit))
        base = (frame, tuple(-v for v in frame))
        lift = SocketLift(base, 128, 64, Random(78421), by_sign=True)
        source = record_source(ordinary_rows(tuple(lift.materialize())))
        lengths = [l for l in range(2, len(source.stars)+1, 2) if not len(source.stars) % l]
        matches = dict(full_block_quotients(source, lengths))
        assert 128 in matches
        truth = matches[128]
        reconstructed = {}
        for original_type, cloud in lift.clouds.items():
            keys = {truth.coordinates[name] for name in cloud}
            assert len(keys) == 1
            reconstructed[original_type] = next(iter(keys))[0]
        assert len(set(reconstructed.values())) == 60
        scores = 0
        for length, quotient in matches.items():
            names = {abs(v) for row in quotient.rows for v in row}
            for _ in range(5):
                word = {v:rng.randrange(2) for v in names}
                old_loss = literal_score(quotient.rows, word)
                assert literal_score(source.rows, quotient.lift_word(word)) == length * old_loss
                scores += 1
        tests.append((sorted(matches), scores))
    return tests


if __name__ == "__main__":
    print("Systematic-column agreements and rejected coordinate systems", systematic_columns(), flush=True)
    print("Exact inverse sizing tests and ambiguous lists", compare_small(), flush=True)
    print("Registered sizes and longest pivot count in bits", registered(), flush=True)
    print("Received signed quotients and literal word scores", received(), flush=True)
