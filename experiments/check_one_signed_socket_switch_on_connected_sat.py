"""Price an actual signed socket exchange on connected numbered SAT inputs."""

from collections import Counter
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from css_regular_recognition import linear_solve
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import (
    full_block_quotients, record_from_native, record_source,
)
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from shared_quantum_phases import homogeneous_kernel


def rank_change(rows, changed_equations, column_pair):
    """Predict rank(A + s d^T) - rank(A) over F2, using two linear solves."""
    preimage = linear_solve(zip(rows, changed_equations, strict=True))
    separates = linear_solve([*((row, 0) for row in rows), (column_pair, 1)])
    if preimage is None:
        return int(separates is not None)
    if separates is not None:
        return 0
    return -((column_pair & preimage).bit_count() % 2)


def abstract_ranks():
    tested = Counter()
    for rows in product(range(8), repeat=3):
        rank = 3 - len(homogeneous_kernel(3, rows))
        for changed in product((0, 1), repeat=3):
            for pair in range(8):
                new = [row ^ (pair if selected else 0)
                       for row, selected in zip(rows, changed, strict=True)]
                difference = 3 - len(homogeneous_kernel(3, new)) - rank
                assert rank_change(rows, changed, pair) == difference
                tested[difference] += 1
    return tested


def unsigned_stars(rows):
    masks = []
    for start in range(0, len(rows), 30):
        names = [abs(v) for row in rows[start:start + 30] for v in row[1:]]
        assert len(set(names)) == len(names) == 60
        masks.append(sum(1 << (v - 1) for v in names))
    return masks


def check_matrix_switch(before, after, length):
    changed = [(i, j) for i, row in enumerate(before) for j in range(3)
               if row[j] != after[i][j]]
    assert len(changed) == 2
    (i, j), (k, l) = changed
    v, w = before[i][j], before[k][l]
    assert i // 30 != k // 30 and j and l and v * w > 0 and v != w
    assert (after[i][j], after[k][l]) == (w, v)
    pair = (1 << (abs(v) - 1)) ^ (1 << (abs(w) - 1))
    struck = {i // 30, k // 30}
    old_masks, new_masks = unsigned_stars(before), unsigned_stars(after)
    old, new, switches = [], [], []
    for pivot in range(len(old_masks)):
        first = pivot - pivot % length
        if pivot != first:
            old.append(old_masks[pivot] ^ old_masks[first])
            new.append(new_masks[pivot] ^ new_masks[first])
            switches.append((first in struck) ^ (pivot in struck))
    assert new == [row ^ (pair if s else 0) for row, s in zip(old, switches, strict=True)]
    width = max(mask.bit_length() for mask in old_masks)
    change = rank_change(old, switches, pair)
    assert change == len(homogeneous_kernel(width, old)) - len(homogeneous_kernel(width, new))
    return change


def projected_rows(rows, length):
    _, quotient = next(full_block_quotients(record_source(rows), (length,)))
    def translate(literal):
        name, phase = quotient.coordinates[abs(literal)]
        return -name if (literal < 0) ^ phase else name
    return tuple(tuple(translate(v) for v in row) for row in rows)


def small_switch(inventory):
    raw = numbered_rows(inventory, 4)
    before = []
    for i, (pivot, left, right) in enumerate(raw):
        def split(value):
            if abs(value) == 17 and i // 30 % 4 >= 2:
                return 136 if value > 0 else -136
            return value
        before.append((pivot + (1 if pivot > 0 else -1), split(left), split(right)))
    after = before.copy()
    i, k = 360, 1140
    p, a, b = before[i]
    q, c, d = before[k]
    assert (a, c) == (-17, -136) and abs(b) != abs(d)
    after[i], after[k] = (p, c, b), (q, a, d)
    assert check_matrix_switch(before, after, 4) == 0
    assert check_matrix_switch(before, after, 2) == 1
    assert projected_rows(before, 4) == projected_rows(after, 4)
    for rows in (before, after):
        _, q = next(full_block_quotients(record_source(rows), (4,)))
        assert q.coordinates[17] == q.coordinates[136]
        assert len({q.coordinates[v][0] for v in range(1, 137)}) == 135
    return before, after


def materialize(lift):
    return ordinary_rows(tuple(lift.materialize()))


def check_regular(rows, lift, expected):
    sockets = Counter(v for _, a, b in rows for v in (a, b))
    assert len(sockets) == 720 and set(sockets.values()) == {30}
    _, q = next(full_block_quotients(record_source(rows), (lift.copies,)))
    exterior = {v for cloud in lift.clouds.values() for v in cloud}
    classes = {q.coordinates[v][0] for v in exterior}
    assert len(classes) == expected
    for name, cloud in lift.clouds.items():
        if expected == 135 or name != 17:
            assert len({q.coordinates[v] for v in cloud}) == 1
    return len(classes)


def regular_switches(inventory):
    base = [frame for frame, weight in inventory for _ in range(weight)]
    lift = SocketLift(base, 30, 60, Random(2831), by_sign=True)
    before = materialize(lift)
    # Keep the independent placements of every other signed type for the rank control.
    placements = {g: [lift.labels[i][j] - lift.clouds[abs(g)].start for i, j in ports]
                  for g, ports in lift.groups.items()}
    assert (lift.edge((90, 0))[1], lift.edge((271, 0))[1]) == (40, 42)
    lift.swap((90, 0), (271, 0))
    after = materialize(lift)
    assert check_matrix_switch(before, after, 30) == 0
    assert check_regular(before, lift, 135) == check_regular(after, lift, 135)
    assert projected_rows(before, 30) == projected_rows(after, 30)

    for g in (17, -17):
        placements[g] = [index // 30 for index in range(len(placements[g]))]
    arranged = SocketLift(base, 30, 60, placements=placements, by_sign=True)
    ports = arranged.groups[-17]
    exchanges = [(ports[30 * h + h], ports[30 * (h + 1) + h]) for h in range(4)]
    rows = materialize(arranged)
    counts = [check_regular(rows, arranged, 139)]
    for index, (left, right) in enumerate([*exchanges, exchanges[-1]]):
        arranged.swap(left, right)
        new = materialize(arranged)
        assert check_matrix_switch(rows, new, 30) == (1 if index < 4 else -1)
        counts.append(check_regular(new, arranged, (138, 137, 136, 135, 136)[index]))
        rows = new
    return before, after, counts


def literal_replay(rows, mask, expected, *, run_cut):
    n = max(abs(v) for row in rows for v in row[1:])
    exterior = {v: (mask >> (v - 1)) & 1 for v in range(1, n + 1)}
    assert literal_score(rows, optimal_word(rows, exterior)) == expected
    result = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed = [clause for block in blocks for clause in block]
        Random(8743).shuffle(printed)
        source, mode = record_from_native(printed)
        assert source.rows == tuple(rows) and mode == decorated
        stars = {star.pivot: source.rows[30*i:30*i+30] for i, star in enumerate(source.stars)}
        identity = {abs(v): abs(v) for row in printed for v in row}
        # This word is computed from the received positive rows, without clone labels.
        pairs = [(a, b) for p, a, b in source.rows if p > 0]
        opposition = forest_word(pairs)
        assert not parity_error(pairs, opposition)
        fitted = dict.fromkeys(exterior, 0) | opposition
        for bits, target in ((exterior, expected), (fitted, 0)):
            word, cost = complete_literal_word(printed, source.rows, mode, identity, stars, bits)
            assert cost == target == literal_score(printed, word)
        cut_costs = None
        if run_cut:
            cut = verified_ordered_cut_pair(printed)
            cut_costs = tuple(literal_score(printed, word) for word in cut.words)
            assert cut_costs == cut.costs and max(cut_costs) * 16 < 45 * len(stars)
        result.append((len(printed), expected, cut_costs))
    return result


def main():
    print("All binary 3-by-3 rank-one updates", sorted(abstract_ranks().items()), flush=True)
    inventory = path_inventory(2, 3, seed=7411)
    before, after = small_switch(inventory)
    mask = 0x8157D89E3D9E0D0E6992AE8953F5A851D2
    for rows, value in ((before, 134), (after, 135)):
        print("Connected two-clone boundary", literal_replay(rows, mask, value, run_cut=True), flush=True)
    before, after, counts = regular_switches(inventory)
    print("Recovered classes on signed regular exchanges", counts, flush=True)
    mask = 0x417F84905C83AAD738D8212ADB4416B0E6B774B88CCC27AE8C867AA4E24A5E3F1311E3C8DA0F56B7E3AF7C495
    for rows, value in ((before, 1012), (after, 1013)):
        print("Regular signed-socket boundary", literal_replay(rows, mask, value, run_cut=False), flush=True)


if __name__ == "__main__":
    main()
