"""Exhaust the permissible masks, singleton source transcripts and hash-isolation law."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import ceil

import numpy as np

from coherent_entry_selection_on_a_matching_with_one_extra_cell import search
from fixed_permission_masks_on_numbered_matching_supergraphs import permutation_edges
from locally_writing_matching_masks_from_sat_assignment_tests import (
    board, decode_rectangle, grouped_entry, satisfies, split_rectangle,
)


def compare_mask_families():
    tested = coexist = 0
    for side in (2, 3):
        matchings = tuple(permutation_edges(p) for p in permutations(range(side)))
        full = (1 << (side * side)) - 1
        for p, q in product(matchings, repeat=2):
            for j in range(side * side):
                extra = 1 << j
                if q & extra:
                    continue
                z = q | extra
                masks = [keep for keep in range(full + 1) if keep & p == p and keep & z == q]
                assert bool(masks) == (not p & extra)
                if masks:
                    assert p | q in masks
                else:
                    assert (p & ~z) and p & extra
                # Even different feasible families share the SAME mask p when p survives.
                if p & z == p:
                    assert q == p and p in masks
                tested += 1
                coexist += len(masks)
    print("Pairs of labelled promises and literal common masks:", tested, coexist)


def writer_checks():
    priced = covered = arbitrary_masks = total = 0
    for m in range(1, 9):
        universe = 1 << m
        for side in range(3, 10):
            for hub in (False, True):
                groups = side - int(hub)
                p = permutation_edges(range(side))
                all_queries = []
                for i in range(side):
                    touched = []

                    def read(w):
                        touched.append(w)
                        return False

                    assert grouped_entry(m, side, i, i, read, hub=hub)
                    assert len(touched) <= ceil(universe / groups)
                    all_queries.extend(touched)
                assert sorted(all_queries) == list(range(universe))
                priced += len(all_queries)
                if hub:
                    assert grouped_entry(m, side, 0, 0, lambda w: True, hub=True)
                for w in range(universe):
                    z = board(side, lambda i, j: grouped_entry(m, side, i, j,
                                                               lambda s: s == w, hub=hub))
                    lost = p & ~z
                    gained = z & ~p
                    assert lost.bit_count() == 1 and gained.bit_count() == 2
                    changed_row = (lost.bit_length() - 1) // side
                    neighbor = 0 if hub else (changed_row + 1) % side
                    mandatory = 1 << (neighbor * (side + 1))
                    assert z & mandatory
                    permutation = list(range(side))
                    permutation[changed_row], permutation[neighbor] = neighbor, changed_row
                    assert z ^ mandatory == permutation_edges(permutation)
                    covered += 1
                    if side == 3 and m <= 4:
                        for mask in range(1 << 9):
                            if mask & z == z ^ mandatory:
                                assert mask & p != p and (not hub or not mask & 1)
                                arbitrary_masks += 1
    for bits in (1, 2, 3):
        size = 1 << bits
        for side in (3, 4):
            ps = {permutation_edges(p) for p in permutations(range(side))}
            for truth in range(1 << size):
                z = board(side, lambda i, j: grouped_entry(bits, side, i, j,
                                                           lambda s: truth >> s & 1, hub=True))
                matches = {p for p in ps if z & p == p}
                if not truth:
                    assert matches == {permutation_edges(range(side))}
                elif matches:
                    assert len(matches) == 1 and z ^ matches.pop() == 1
                else:
                    active = [i for i in range(1, side) if z >> (i * side) & 1]
                    assert len(active) >= 2
                    assert all((z >> (i * side)) & ((1 << side) - 1) == 1 for i in active)
                total += 1
    print("Reference diagonal membership probes, covered singleton changes, legal masks,"
          " all-weight hub boards:", priced, covered, arbitrary_masks, total)


def rectangular_decisions():
    total = verified = checked_masks = 0
    for bits in (1, 2, 3):
        universe = 1 << bits
        side = (1 << (bits // 2)) + (1 << (bits - bits // 2))
        identity = permutation_edges(range(side))
        for truth in range(1 << universe):
            excluded = [w for w in range(universe) if not truth >> w & 1]
            # One clause forbids each excluded word; the resulting CNF is total.
            clauses = [tuple(-j if w & (1 << (j-1)) else j for j in range(1, bits+1))
                       for w in excluded]
            z = board(side, lambda i, j: split_rectangle(bits, i, j, lambda w: satisfies(clauses, w)))
            assert identity & z == identity
            row_mask = (1 << side) - 1
            double = any(((z >> (i * side)) & row_mask).bit_count() >= 2 for i in range(side))
            assert double == bool(truth)
            full = (1 << (side * side)) - 1
            assert (full & z == identity) == (not truth)
            # The two NP certificates for rejection also cover a missing diagonal.
            for keep in (identity, full, full ^ 1, full ^ (1 << (side - 1))):
                absent_diagonal = any(not keep >> (i * (side + 1)) & 1 for i in range(side))
                retained_word = any(
                    keep >> cell & 1 and satisfies(clauses, word)
                    for cell in range(side * side)
                    if (word := decode_rectangle(bits, side, cell)) is not None)
                assert (keep & z != identity) == (absent_diagonal or retained_word)
                checked_masks += 1
            for k in range(side * side):
                if (z & ~identity) >> k & 1:
                    word = decode_rectangle(bits, side, k)
                    assert word is not None and satisfies(clauses, word) and truth >> word & 1
                    verified += 1
            total += 1
    print("Source CNFs, verified decoded exceptions and succinct verification controls:",
          total, verified, checked_masks)


def exact_group_search():
    calls = 0
    worst = 0.
    for size in (1, 2, 4, 8, 16, 32):
        circuit = search(size, 1)
        for marked in (None, *range(size)):
            marks = np.arange(size) == (-1 if marked is None else marked)
            unitary = circuit.unitary(marks)
            state = unitary[:, 0].copy()
            # Flip the verified bit in the active branch and uncompute.
            state[size:] *= 1 - 2 * marks.astype(int)
            result = unitary.T @ state
            target = np.zeros(2 * size)
            target[0] = 1 if marked is None else -1
            error = np.linalg.norm(result - target)
            assert error < 2e-13
            worst = max(worst, float(error))
            calls += 1
    print("Actual verified and uncomputed group-search laws and maximum state error:", calls, worst)


def isolation_checks():
    # Exhaust all affine maps at the correct number of rows. Independent moments
    # also cover larger k; the direct two-variable control includes every fiber.
    n = 2
    least = Fraction(1)
    tested = 0
    for size in range(1, 1 + (1 << n)):
        k = size.bit_length() if size & (size - 1) == 0 else size.bit_length() + 1
        for chosen in combinations(range(1 << n), size):
            isolated = maps = 0
            for rows in product(range(1 << n), repeat=k):
                buckets = [0] * (1 << k)
                for w in chosen:
                    value = sum(((row & w).bit_count() % 2) << bit for bit, row in enumerate(rows))
                    buckets[value] += 1
                isolated += buckets.count(1)
                maps += 1 << k
            probability = Fraction(isolated, maps)
            assert 2 * size <= (1 << k) < 4 * size
            assert probability >= Fraction(3, 16)
            least = min(least, probability)
            tested += maps
    print("Affine restrictors on nonempty two-variable truth sets and least isolation probability:",
          tested, least)


if __name__ == "__main__":
    compare_mask_families()
    writer_checks()
    rectangular_decisions()
    exact_group_search()
    isolation_checks()
