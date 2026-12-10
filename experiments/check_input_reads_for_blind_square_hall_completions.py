"""Test disjoint native menus, exact bounded-query decisions, and the physical incidence projection."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import comb, perm
from random import Random

from blind_hall_coverage_on_a_fixed_square_support import easy_word, encode, permutations_for_blocks
from check_blind_coverage_on_length_only_square_hosts import YES, native_rank_and_word
from reading_permissions_for_blind_square_hall_completions import (
    GADGET, HiddenPermissionProjection, bit_projection, hidden_clauses, report_from_matching, selector,
)


def rotated(row, s):
    return row[s:] + row[:s]


def original_menus():
    choices = permutations_for_blocks(4)
    inputs = [encode(YES), encode((rotated(YES[0], 1), *YES[1:]))]
    actual = [set(), set()]
    full = Counter()
    for choices01 in product((0, 1), repeat=16):
        report = tuple(report_from_matching(choices01[i:i+4]) for i in range(0, 16, 4))
        guess = sum(opts[b] for opts, b in zip(choices, choices01, strict=True))
        if None not in report:
            full[report] += 1
        for i, (n, x) in enumerate(inputs):
            rank, word = native_rank_and_word(n, x | guess)
            if rank < n:
                assert rank == n-1 and word == selector(report)[1]
                actual[i].add(choices01)
    assert [len(group) for group in actual] == [4, 16]
    assert actual[0].isdisjoint(actual[1])
    assert (inputs[0][1] ^ inputs[1][1]).bit_count() == 12
    assert len(full) == 3**4 and all(c == 4**r.count(2) for r, c in full.items())
    for shifts in product(range(3), repeat=4):
        rows = tuple(rotated(row, s) for row, s in zip(YES, shifts, strict=True))
        report = tuple(next(i for i, v in enumerate(row) if v in (0, 4)) for row in rows)
        n, x = encode(rows)
        guess, named = selector(report)
        assert native_rank_and_word(n, x | guess) == (n-1, named)
    print("side 33 raw ranks, disjoint menu sizes, distinct reports, union size",
          2*2**16, [len(s) for s in actual], len(full), sum(full.values()), flush=True)


def test_inputs():
    assert [bits for bits in product((0, 1), repeat=6)
            if all(sum(bits[v] for v in row) == 1 for row in GADGET)] == [(1, 0, 0, 0, 0, 1)]
    rng = Random(703311)
    count = words = largest = 0
    for k in (1, 2, 3, 8, 16):
        projector = HiddenPermissionProjection(k)
        if k <= 2:
            examples = product(permutations(range(k)), product(range(3), repeat=k))
        else:
            examples = [(rng.sample(range(k), k), rng.choices(range(3), k=k)) for _ in range(5)]
        for pi, labels in examples:
            old = hidden_clauses(pi, labels)
            n, x = encode(old)
            assert set(Counter(u for row in old for u in row).values()) == {3}
            assert n == projector.n
            # Read the actually produced permission matrix, never the input manifest.
            reads = 0
            def positive(u, v):
                nonlocal reads
                reads += 1
                return 1 ^ ((x >> (n*u+v)) & 1)
            (guess, word), decoded = projector.recover(positive)
            assert decoded == tuple(labels) and reads <= 3*k*k
            assert native_rank_and_word(n, x | guess) == (n-1, word)
            easy = easy_word(len(old))
            assert all(not ((x >> (n*u)) & (easy >> n)) for u in range(n) if easy >> u & 1)
            if k <= 3:
                cells = product(range(n), repeat=2)
            else:
                cells = [(rng.randrange(n), rng.randrange(n)) for _ in range(150)]
                cells += [(u, v) for u in projector.last for v in projector.payload]
                cells += [(v, u) for u in projector.first for v in projector.payload]
            for u, v in cells:
                assert bit_projection(projector.entry(u, v), pi, labels) == (x >> (n*u+v) & 1)
                count += 1
            largest = max(largest, reads)
            words += 1
    print("raw projected cells, saturations, largest actual read count", count, words, largest, flush=True)


def finite_optimum():
    k = 2
    cases = [(pi, labels) for pi in permutations(range(k)) for labels in product(range(3), repeat=k)]
    proj = HiddenPermissionProjection(k)
    encoded = [encode(hidden_clauses(pi, labels))[1] for pi, labels in cases]
    # Generate the decision tests from actual binary cells in the 97-by-97 boards.
    all_cases = (1 << len(cases))-1
    tests = set()
    for cell in range(proj.n**2):
        mask = sum(((x >> cell) & 1) << j for j, x in enumerate(encoded))
        if mask not in (0, all_cases):
            tests.add(mask)
    labels = {label: sum(1 << i for i, (_, s) in enumerate(cases) if s == label)
              for label in product(range(3), repeat=k)}

    @cache
    def optimum(active, depth):
        stop = max((active & mask).bit_count() for mask in labels.values())
        if not depth or stop == active.bit_count():
            return stop
        scores = [stop]
        for test in tests:
            yes = active & test
            if yes and yes != active:
                scores.append(optimum(yes, depth-1) + optimum(active ^ yes, depth-1))
        return max(scores)

    scores = [optimum(all_cases, depth) for depth in range(9)]
    assert scores[0] == 2 and scores[-1] == len(cases)
    print("18 actual boards, distinct raw queries, optimal success numerators at depths 0 through 8",
          len(tests), scores, flush=True)


def transcript_bound(k, budget):
    h = (k+1)//2
    hit = Fraction(comb(budget, h), perm(k, h))
    return min(Fraction(1), hit + Fraction(1, 3**(k-h+1)))


if __name__ == "__main__":
    original_menus()
    test_inputs()
    finite_optimum()
    print("64 hidden rows, 128 read success upper", float(transcript_bound(64, 128)))
