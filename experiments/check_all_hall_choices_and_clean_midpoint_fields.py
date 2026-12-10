"""Check every Hall choice on small deficient boards and clean midpoint observations."""

from itertools import permutations, product
from random import Random

from check_succinct_reversible_clocks_and_modified_matching_rows import quantified_truth, truth_cnf
from forced_hall_bits_of_satisfiable_reversible_orbit_boards import observed_clock_board, source_board
from succinct_reversible_orbits_in_a_fixed_matching_proof import ClockPermutation, Gate


def orbit_partition(order):
    remaining = set(range(len(order)))
    parts = []
    while remaining:
        x = min(remaining)
        part = set()
        while x in remaining:
            remaining.remove(x)
            part.add(x)
            x = order[x]
        parts.append(part)
    return parts


def check_every_hall_set():
    boards = subsets = reports = 0
    for n in range(2, 8):
        for order in permutations(range(n)):
            if any(x == y for x, y in enumerate(order)):
                continue
            parts = orbit_partition(order)
            for s, t in permutations(range(n), 2):
                if any(s in part and t in part for part in parts):
                    continue
                cells = [(1 << i) | (1 << j) for i, j in enumerate(order)]
                cells[s] = cells[t]
                seen = set()
                # Reuse union of the previous subset and one newly inserted named row.
                neighborhoods = [0]*(1 << n)
                for left in range(1, 1 << n):
                    bit = left & -left
                    neighbors = neighborhoods[left ^ bit] | cells[bit.bit_length()-1]
                    neighborhoods[left] = neighbors
                    excess = left.bit_count()-neighbors.bit_count()
                    assert excess <= 1
                    if excess == 1:
                        assert left == (neighbors | (1 << s))
                        assert not neighbors & (1 << s) and neighbors & (1 << t)
                        assert all(len([v for v in part if neighbors >> v & 1]) in (0, len(part))
                                   for part in parts)
                        seen.add(neighbors)
                assert len(seen) == 1 << (len(parts)-2)
                boards += 1
                subsets += 1 << n
                reports += len(seen)
    return boards, subsets, reports


def check_mirrors():
    rng = Random(43035)
    formulas = observations = 0
    for d in range(5):
        for letters in product("AE", repeat=d):
            prefix = "".join(letters)
            truths = (range(1 << (1 << d)) if d <= 2
                      else [0, (1 << (1 << d))-1, rng.getrandbits(1 << d)])
            for truth in truths:
                q = quantified_truth(prefix, truth)
                board = source_board(prefix, truth_cnf(d, truth))
                for start in (board.s, board.t):
                    x = start
                    for _ in range(board.half):
                        x = board.successor(x)
                    assert x == ((start ^ board.s) ^ q)
                    for _ in range(board.half):
                        x = board.successor(x)
                    assert x == start
                    observations += 2
                formulas += 1
    return formulas, observations


def check_arbitrary_clocks():
    # Store all per-gate input tables; include a malformed gate interpreted as identity.
    options = (None, Gate(0), Gate(1), Gate(0, (1,)), Gate(1, (0,)), Gate(0, (0,)))
    selectors = checks = 0
    for gates in product(options, repeat=4):
        p = ClockPermutation(2, 2, gates.__getitem__)
        copied = observed_clock_board(p)
        for data in range(4):
            result = data
            for _ in gates:
                result = p.step(result)
            assert result < 4
            for answer in (0, 1):
                clean_input = 2*data+answer
                first = copied.s ^ clean_input
                x = first
                for _ in range(copied.half):
                    x = copied.successor(x)
                assert x == (clean_input ^ (result & 1))
                for _ in range(copied.half):
                    x = copied.successor(x)
                assert x == first
                checks += 2
        selectors += 1
    return selectors, checks


if __name__ == "__main__":
    print("Separated orbit boards, all left subsets, attainable Hall choices:", check_every_hall_set())
    print("Mirrored QBFs, clean midpoint and endpoint observations:", check_mirrors())
    print("Arbitrary gated clocks, compute-copy-uncompute midpoint/endpoint tests:", check_arbitrary_clocks())
