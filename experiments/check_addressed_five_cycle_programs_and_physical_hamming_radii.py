"""Check the random-access commutator clock and the density in the full native word."""

from fractions import Fraction
from itertools import product
from random import Random

from check_succinct_reversible_clocks_and_modified_matching_rows import quantified_truth, truth_cnf
from disjoint_switches_for_almost_regular_half_clique import addressed_edge_panel
from random_access_five_lane_hall_words import (
    FiveLaneBoard, ID, TARGET, commutator_table, inverse, marked_field, marker_size,
    sample_field, word_size,
)


def expanded(prefix, truth, level, values, target, negative):
    if level == len(prefix):
        return [target if (bool(truth >> values & 1) ^ negative) else ID]
    q = prefix[level]
    reverse_result = (q == "E") ^ negative
    a, b = commutator_table()[inverse(target) if reverse_result else target]
    left = expanded(prefix, truth, level+1, values, a, q == "E")
    right = expanded(prefix, truth, level+1, values | (1 << level), b, q == "E")
    rev = lambda gates: [inverse(g) for g in reversed(gates)]
    return left+right+rev(left)+rev(right)+[target if reverse_result else ID]


def group_and_orbits():
    rng = Random(5147)
    formulas = gates = positions = 0
    for d in range(6):
        for qs in product("AE", repeat=d):
            prefix = "".join(qs)
            values = (range(1 << (1 << d)) if d <= 2 else
                      (0, (1 << (1 << d))-1, rng.getrandbits(1 << d)))
            for truth in values:
                board = FiveLaneBoard(prefix, truth_cnf(d, truth))
                answer = quantified_truth(prefix, truth)
                sequence = expanded(prefix, truth, 0, 0, TARGET, False)
                assert len(sequence) == board.length
                assert [board.forward_gate(j) for j in range(board.length)] == sequence
                forward = list(ID)
                for gate in sequence:
                    forward = [gate[x] for x in forward]
                assert tuple(forward) == (TARGET if answer else ID)
                # Walk the actual circuit on all five lanes through both dwell boundaries.
                lanes = list(range(5))
                for j in range(board.period):
                    if board.length <= j <= board.period-board.length:
                        assert lanes[0 if not answer else 1] == 0
                        positions += 1
                    g = board.gate(j)
                    lanes = [g[x] for x in lanes]
                assert lanes == list(range(5))
                assert board.mark_count*10 == board.side
                assert marker_size(board)*3200 > word_size(board.side)
                gates += len(sequence)
                formulas += 1
    return formulas, gates, positions


def edge_at(vertices, k):
    low, high = 0, vertices-1
    while high > low+1:
        a = (low+high)//2
        if a*(2*vertices-a-1)//2 <= k:
            low = a
        else:
            high = a
    return low, low+1+k-low*(2*vertices-low-1)//2


def literal_address_test():
    rng = Random(88175)
    d = 96
    board = FiveLaneBoard("AE"*(d//2), ((1, d), (-2, 4), (-4, -d)))
    total = 2*board.side+2
    checks = gates = 0
    for _ in range(2048):
        j = rng.randrange(board.length)
        assert sorted(board.forward_gate(j)) == list(ID)
        assert board.gate(board.period-1-j) == inverse(board.forward_gate(j))
        gates += 2
        field, complement = sample_field(board, rng.getrandbits)
        edge, residue = divmod(field-1, 324)
        gate, residue = divmod(residue, 108)
        copy, residue = divmod(residue, 18)
        window, _ = divmod(residue, 3)
        assert gate in (0, 1)
        a, b = edge_at(total, edge)
        marked = (a, b)[gate]
        clock, lane = divmod(marked, 5)
        assert lane == 0 and board.length <= clock <= board.period-board.length
        for x, y in product((0, 1), repeat=2):
            _, _, actual = addressed_edge_panel(edge, x, y, gate, copy, window)
            assert actual[field] ^ complement == (x, y)[gate]
            checks += 1
    return d, board.side.bit_length(), gates, checks


def controls():
    b = FiveLaneBoard("", ())
    seen = [(marked_field(b, j)) for j in range(marker_size(b))]
    assert len({s for s, _ in seen}) == len(seen)
    # Exact uniformity conditional on success for all bit strings of one trial.
    draws = [(sample_field(b, lambda width: j, attempts=1))
             for j in range(1 << (len(seen)-1).bit_length())]
    assert [x for x in draws if x is not None] == seen
    assert sample_field(b, lambda width: (1 << width)-1, attempts=12) is None
    assert Fraction(len(seen), word_size(b.side)) == Fraction(756, 2330613)
    # One address-dependent edit suffices when the candidate word may change after the query.
    for truth in (0, 1):
        values = bytearray(truth ^ sign for _, sign in seen)
        for rank, (_, sign) in enumerate(seen):
            values[rank] ^= 1
            assert (values[rank] ^ sign) != truth
            values[rank] ^= 1
    return len(seen), len(draws), Fraction(len(seen), word_size(b.side))


if __name__ == "__main__":
    print("Quantified programs, gate indices, full five-lane dwell observations:", group_and_orbits())
    print("Growing depth, side bit length, direct/inverse gates, true first-panel fields:",
          literal_address_test())
    print("Full finite marked set, one-round coin strings, marked/full ratio:", controls())
