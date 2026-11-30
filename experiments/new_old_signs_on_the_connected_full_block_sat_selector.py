"""Generate a fresh finite chart packet after changing signs on the old connected SAT source."""

from collections import Counter
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from connected_five_clause_folded_sat_fixture import (
    encode_frames, numbered_rows, old_chain, path_charts, path_frames, path_inventory, projection,
)
from exterior_pair_waves_before_pivot_repair import discover_pivots, role_rows
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths, verified_ordered_cut_pair
from repeated_star_parities_in_the_signed_socket_lift import recover
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


CORNERS = ((7, 0, 5, 3, 1), (0, 4, 7, 2, 3), (6, 5, 0, 7, 1))


def changed_old_source(cores):
    """Name a forbidden assignment at each signed old clause, before forming right charts."""
    if cores not in (2, 3):
        raise ValueError("the held finite signings use two or three cores")
    return tuple(tuple(-abs(v) if CORNERS[i // 5][i % 5] & (1 << j) else abs(v)
                       for j, v in enumerate(row)) for i, row in enumerate(old_chain(cores)))


def check_old_source(rows):
    # This truth assignment is used only to verify the old input, never to select a chart or word.
    held = dict(enumerate((0, 1, 1, 1, 0, 0, 0, 1, 0)[:3 * (len(rows) // 5)], start=1))
    reference = old_chain(len(rows) // 5)
    assert literal_score(rows, held) == 0
    assert literal_score(rows, dict.fromkeys(held, 1)) == len(rows) // 5
    assert literal_score(rows, dict.fromkeys(held, 0)) > 0
    assert tuple(tuple(map(abs, r)) for r in rows) == tuple(tuple(map(abs, r)) for r in reference)
    assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}

    def sign_minimum(source, site):
        signs = [v < 0 for row in source for v in row if abs(v) == site]
        return min(sum(signs), len(signs) - sum(signs))

    assert sign_minimum(rows, 1) == 1 and sign_minimum(reference, 1) == 2
    assert sorted(sign_minimum(rows, v) for v in held) != sorted(sign_minimum(reference, v) for v in held)
    counts = [sum(literal_score(source, dict(zip(held, bits))) == 0
                  for bits in product((0, 1), repeat=len(held))) for source in (reference, rows)]
    assert counts == ([14, 11] if len(held) == 6 else [56, 37])
    return held


def expanded_table(cells, small):
    """Fold a truth table on all 49 satisfying pairs at its first assignment."""
    values = sum(((small >> cell) & 1) << i for i, cell in enumerate(cells))
    sign = values & 1
    folded = values ^ (((1 << len(cells)) - 1) if sign else 0)
    assert all((((folded >> i) & 1) ^ sign) == ((small >> c) & 1) for i, c in enumerate(cells))
    return folded, -1 if sign else 1


def chart_frames(old_rows, fixed_size):
    """Build the actual pre-encoding tables and assignment-dependent multiplicities."""
    cores = len(old_rows) // 5
    charts = path_charts(cores, old_source=old_rows)
    frozen = tuple((3 * cores + abs(v)) * (-1 if v < 0 else 1) for v in charts[0])
    multiplicities = []
    for left, right in zip(charts, charts[1:]):
        common = min(set(map(abs, left)).intersection(map(abs, right)))
        cells = projection(left, frozen, common)
        if fixed_size:
            # Each active right assignment occurs with all seven satisfying frozen assignments.
            multiplicities.append(sum(c < 2 for c in cells) // 7)
        else:
            multiplicities.append(cells.count(0))
    # Link functions 0 and 10 depend only on the frozen bit. The opposed quartet uses
    # the first variable of chart zero. These are actual 49-bit right truth tables.
    tables = {}
    for node, row in enumerate(charts):
        cells = projection(row, frozen, abs(row[0]))
        assert len(cells) == 49 and set(cells) == set(range(4))
        for h in (0, 2, 4, 10, 14):
            tables[node, h] = expanded_table(cells, h)
        assert len({tables[node, h][0] for h in (0, 2, 4, 10, 14)}) == 5
        # The two translated left endpoints have exactly the original pair difference.
        actual_masks = {}
        for h in (0, 4, 10, 14):
            folded, phase = tables[node, h]
            actual_masks[h] = folded ^ (((1 << len(cells)) - 1) if phase < 0 else 0)
        assert actual_masks[0] ^ actual_masks[10] == actual_masks[4] ^ actual_masks[14]

    def lift(frame, translate):
        result = []
        for j, ((node, small, index), sign) in enumerate(frame):
            name = small ^ 4 if translate and j < 30 else small
            table, phase = tables[node, name]
            result.append(((node, table, index), sign * phase))
        return result

    actual = []
    for i, (frame, weight) in enumerate(path_frames(charts, frozen, 1, True)):
        retained = multiplicities[i] if i < len(multiplicities) else 1
        actual.append((lift(frame, False), weight * retained))
        if fixed_size and i < len(multiplicities):
            actual.append((lift(frame, True), weight * (7 - retained)))
    return actual, tuple(multiplicities), charts


def chart_inventory(old_rows, seed, *, fixed_size=False):
    """Use either zero-cell repetitions or seven active-chart choices at every link."""
    frames, multiplicities, _ = chart_frames(old_rows, fixed_size)
    return encode_frames(frames, seed), multiplicities


def verify_received(printed):
    """This is the complete reader interface. The two word scores use the received clauses."""
    result = verified_ordered_cut_pair(printed)
    domain = {abs(lit) for row in printed for lit in row}
    assert len(result.words) == 2 and all(word.keys() == domain for word in result.words)
    assert all(bit in (0, 1) for word in result.words for bit in word.values())
    costs = tuple(literal_score(printed, word) for word in result.words)
    assert result.costs == costs
    return result.method, result.block_length, result.measured_errors, result.charged_deletion, costs


def diagnose_received(printed):
    """Independently enumerate the accepted lengths after the scored selector call."""
    raw, _ = record_from_native(printed)
    candidates = block_lengths(len(raw.stars))
    valid = tuple(length for length, _ in full_block_quotients(raw, candidates))
    exterior = {abs(v) for row in raw.rows for v in row[1:]}
    if discover_pivots(raw.rows) is None:
        pivots = tuple(star.pivot for star in raw.stars)
        assert set(role_rows(raw.rows, pivots)) == set(pivots)
        blocks = tuple((p,) for p in pivots)
        wrong_roster = (min(exterior), *pivots[1:])
        for proposed in (None, wrong_roster):
            try:
                recover(raw.rows, blocks, designated_pivots=proposed)
            except ValueError:
                continue
            raise AssertionError("an anonymous or defective roster passed the ambiguity control")
    constant = tuple(literal_score(raw.rows, optimal_word(raw.rows, dict.fromkeys(exterior, b)))
                     for b in (0, 1))
    degrees = Counter(abs(v) for row in raw.rows for v in row[1:])
    return valid, constant, tuple(sorted(Counter(degrees.values()).items()))


def score_both_printers(inventory, copies):
    source = numbered_rows(inventory, copies)
    results = []
    histograms = []
    for decorated in (False, True):
        printed = [row for block in print_native(source, decorated)[2] for row in block]
        rng = Random(9017 + int(decorated))
        rng.shuffle(printed)
        for i, row in enumerate(printed):
            shift = rng.randrange(3)
            printed[i] = row[shift:] + row[:shift]
        receipt = verify_received(printed)
        valid, constant, degrees = diagnose_received(printed)
        assert receipt[1] is None or receipt[1] in valid
        results.append((len(printed), receipt, valid, constant))
        histograms.append(degrees)
    assert histograms[0] == histograms[1]
    return results, histograms[0]


def held_word_control(old_rows, held, copies, seed, *, fixed_size):
    """An external comparator with the old witness and codebook, run after the blind tests."""
    assert literal_score(old_rows, held) == 0
    frames, _, charts = chart_frames(old_rows, fixed_size)
    inventory = encode_frames(frames, seed)

    def index(row):
        valid = [bits for bits in product((0, 1), repeat=3)
                 if any(bit != int(lit < 0) for lit, bit in zip(row, bits))]
        return valid.index(tuple(held[abs(v)] for v in row))

    frozen = index(charts[0])
    slots = [7 * index(row) + frozen for row in charts]
    exterior = {}
    for (raw, _), (printed, _) in zip(frames, inventory[::2], strict=True):
        for ((node, table, _), sign), lit in zip(raw, printed, strict=True):
            physical_name = sign * lit
            bit = ((table >> slots[node]) & 1) ^ (physical_name < 0)
            assert exterior.setdefault(abs(lit), bit) == bit

    rows = numbered_rows(inventory, copies)
    stars = role_rows(rows, {abs(p) for p, _, _ in rows})
    costs = []
    link_rows = rows[:-4 * copies * 30]
    for flip in (0, 1):
        raw = optimal_word(rows, {v: value ^ flip for v, value in exterior.items()})
        assert literal_score(link_rows, raw) == 0
        costs.append(literal_score(rows, raw))
    assert max(costs) <= 15 * 4 * copies
    for decorated in (False, True):
        printed = [row for block in print_native(rows, decorated)[2] for row in block]
        identity = {abs(lit): abs(lit) for row in printed for lit in row}
        for flip, expected in enumerate(costs):
            bits = {v: value ^ flip for v, value in exterior.items()}
            word, cost = complete_literal_word(printed, rows, decorated, identity, stars, bits)
            assert literal_score(printed, word) == cost == expected
    return tuple(costs)


def replay(cores, copies, seed, *, fixed_size=False):
    old_rows = changed_old_source(cores)
    check_old_source(old_rows)
    reference, before = chart_inventory(old_chain(cores), seed, fixed_size=fixed_size)
    fresh, after = chart_inventory(old_rows, seed, fixed_size=fixed_size)
    # Changing the old clauses alone in the fixed symbolic menu would not challenge a new print.
    assert path_inventory(cores, seed=seed) == path_inventory(cores, seed=seed, old_source=old_rows)
    pivots = sum(weight * copies for _, weight in fresh)
    reference_pivots = sum(weight * copies for _, weight in reference)
    changed_scores, changed_degrees = score_both_printers(fresh, copies)
    if fixed_size:
        assert reference_pivots == pivots
        original_scores, original_degrees = score_both_printers(reference, copies)
        assert original_degrees != changed_degrees
        if (cores, copies, seed) in ((2, 3, 13217), (3, 3, 13217)):
            for _, result, valid, _ in original_scores + changed_scores:
                assert valid == (3, 1) and result[0:2] == ("full signed banks", 3)
                assert result[-1] == (0, 0)
        return before, after, pivots, original_degrees, changed_degrees, original_scores, changed_scores
    assert pivots != reference_pivots
    assert all(32 * cost < 90 * pivots for _, result, _, _ in changed_scores for cost in result[-1])
    return before, after, reference_pivots, pivots, changed_scores


if __name__ == "__main__":
    for args in ((2, 3, 13217), (3, 3, 13217)):
        print("zero cell", args, replay(*args), flush=True)
        print("seven assignments per link", args, replay(*args, fixed_size=True), flush=True)
        cores, copies, seed = args
        changed = changed_old_source(cores)
        held = check_old_source(changed)
        for changed_input, old, witness in ((True, changed, held), (False, old_chain(cores), dict.fromkeys(held, 1))):
            for fixed_size in (False, True):
                costs = held_word_control(old, witness, copies, seed, fixed_size=fixed_size)
                print("held old witness", cores, changed_input, fixed_size, costs, flush=True)
