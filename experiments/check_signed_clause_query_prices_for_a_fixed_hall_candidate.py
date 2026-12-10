"""Check the actual named read, coherent phase convention, and succinct source comparators."""

from fractions import Fraction
from itertools import accumulate
from math import asin, pi, sqrt
from random import Random

from addressing_every_field_of_a_public_hall_candidate import CandidateBits
from fixed_candidate_distances_on_succinct_hall_boards import distance_by_prefixes, candidate_selection
from physical_clause_queries_on_a_two_lane_hall_clock import TwoLaneBoard
from random_access_five_lane_hall_words import word_size


def test_swap_tables():
    tables = inspected = visits = 0
    rng = Random(51295)
    for length in range(1, 10):
        masks = range(1 << length) if length <= 6 else [rng.getrandbits(length) for _ in range(23)]
        for mask in masks:
            def source(j):
                return (mask >> j) & 1

            board = TwoLaneBoard(length, source, spare_pair=(length % 2 == 0), extra=2)
            names = [board.representative(j) for j in range(length)]
            assert all(board.inspected_clause(s) == (0, j) for j, s in enumerate(names))
            spread = [set(board.toggle_rows(j)) for j in range(length)]
            assert all(len(row) == 8 for row in spread)
            assert len(set.union(*spread)) == 8*length
            seen = set()
            for i in range(board.side):
                neighbors = set(board.neighbors(i))
                assert len(neighbors) == 2
                for j in range(board.side):
                    b, index = board.cell_rule(i, j)
                    assert b ^ (source(index) if index is not None else 0) == (j in neighbors)
                    if index is not None:
                        address = board.final_row(i, j)
                        assert address in spread[index] and board.inspected_clause(address) == (1-b, index)
                        seen.add(address)
                    inspected += 1
            assert seen == set.union(*spread)

            bits = list(accumulate((source(i) for i in range(length)), lambda x, v: x ^ v, initial=0))
            cv = [board.witness_prefix(i, bits.__getitem__) for i in range(board.V+1)]
            selected = [b-a for a, b in zip(cv, cv[1:])]
            true_cycle = {board.t}
            z = board.successor(board.t)
            while z not in true_cycle:
                true_cycle.add(z)
                z = board.successor(z)
            assert bool(mask.bit_count() & 1) == (0 in true_cycle)
            direct = [int(i in true_cycle or i == board.s) for i in range(board.side)]
            direct += [int(i not in true_cycle) for i in range(board.side)]+[0, 0]
            assert selected == direct and cv[-1] == board.side+1
            assert distance_by_prefixes(selected, candidate_selection(board)) > 0

            def phase(rank):
                baseline, j = board.inspected_clause(rank)
                return 1-2*(baseline ^ source(j))

            decision = calls = 0
            for i in range(0, length-1, 2):
                a, b = phase(names[i]), phase(names[i+1])
                # Final Hadamard amplitudes multiplied by two. Exactly one is nonzero.
                assert (a+b)*(a-b) == 0
                decision ^= int(bool(a-b))
                calls += 1
            if length % 2:
                decision ^= int(phase(names[-1]) < 0)
                calls += 1
            assert calls == (length+1)//2 and decision == (mask.bit_count() & 1)
            visits += calls
            tables += 1
    print("Tables, complete board-cell comparisons and pairwise coherent queries",
          tables, inspected, visits, flush=True)


def search_controls():
    # The selective Grover phase is the second sign of the addressed final clause.
    verified = pairs = 0
    for length in range(3, 34):
        q = (length+1)//2
        assert Fraction(1, 3)+Fraction(2*(q-1), 3*length) < Fraction(2, 3)
        assert Fraction(1, 3)+Fraction(2*q, 3*length) >= Fraction(2, 3)
        rounds = round(pi/(4*asin(1/sqrt(length)))-0.5)
        for marked in range(-1, length):
            def source(i):
                return int(i == marked)
            board = TwoLaneBoard(length, source)
            signs = []
            for i in range(length):
                baseline, j = board.inspected_clause(board.representative(i))
                signs.append(1-2*(baseline ^ source(j)))
            amplitudes = [Fraction(1)]*length
            for _ in range(rounds):
                phased = [s*a for s, a in zip(signs, amplitudes)]
                mean = sum(phased)/length
                amplitudes = [2*mean-a for a in phased]
            assert sum(a*a for a in amplitudes) == length
            hit = sum(a*a for a, s in zip(amplitudes, signs) if s == -1)/length
            if marked < 0:
                assert hit == 0
            else:
                assert hit >= Fraction(2, 3)
            verified += 1
            pairs += rounds+1
    print("Exact Grover controls and charged calls including final verification", verified, pairs,
          flush=True)


def succinct_controls():
    seen = []
    length = 1 << 128
    hot = (1 << 119)+539
    for marked in (-1, hot):
        def source(i):
            seen.append(i)
            return int(i == marked)

        board = TwoLaneBoard(length, source, spare_pair=True)
        primitive = lambda k: int(marked >= 0 and marked < k)
        target = CandidateBits(board.side, lambda i: board.witness_prefix(i, primitive))
        candidate = CandidateBits(board.side, board.candidate_prefix)
        width = word_size(board.side)
        rng = Random(93)
        names = [1, 2, 9, width, *(rng.randrange(1, width+1) for _ in range(2048))]
        before = len(seen)
        assert (target.bit(2), target.bit(9)) == (int(marked >= 0), int(marked < 0))
        differences = sum(target.bit(i) != candidate.bit(i) for i in names)
        assert before == len(seen)
        row = board.representative(hot)
        baseline, j = board.inspected_clause(row)
        assert j == hot and baseline == 0 and (baseline ^ source(j)) == (marked >= 0)
        assert 12*180*board.padding*(10*board.side+6) > width
        assert 25000*180*(33*board.V-45)*2*board.original.side < width
        print("128-bit predicate, marked flag, original address bits, target/candidate probes and differences",
              marked >= 0, width.bit_length(), len(names), differences, flush=True)


if __name__ == "__main__":
    test_swap_tables()
    search_controls()
    succinct_controls()
