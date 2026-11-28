"""Literal sign-query minimax checks and full five-row transfer against enumeration."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod
from random import Random
from unittest.mock import patch

from check_positive_clause_balancing import loss
from check_sat_loss_at_five_row_junctions import print_native
from odd_bases_on_signed_source_clauses import join_cells, odd_equation
from perfect_fano_winding import exact_choice
from sign_queries_for_odd_source_cells import (
    COLD, ROTATIONS, NativeCellChain, center_syndrome, oriented_cell,
    rows_from_two_reads, source_from_sign_reads, thermal_table,
)


SCOPES = tuple((1+a, 3+b, 5+(a ^ b)) for a, b in product(range(2), repeat=2))
FAR = center_syndrome(SCOPES, 7)


def read_controls(rng):
    count = named = 0
    assert FAR.bit_count() == 1
    for rotations in product(ROTATIONS, repeat=3):
        cells = [oriented_cell(SCOPES, FAR, rot) for rot in rotations]
        rows = join_cells(cells, 3)
        calls = []
        def query(cell, row, slot):
            calls.append((cell, row, slot))
            return cells[cell][row][slot] < 0
        assert rows_from_two_reads(SCOPES, FAR, 3, query) == cells
        assert len(calls) == 6
        for budget in range(4):
            calls.clear()
            word = source_from_sign_reads(SCOPES, 3, budget, query, rng)
            assert len(calls) == budget
            packed = sum(bit << (v-1) for v, bit in word.items())
            assert all(loss(cell, (packed >> (6*i)) & 63) == 0 for i, cell in enumerate(cells[:budget]))
            assert loss(rows[-2:], packed) == 0
            if budget == 3:
                assert loss(rows, packed) == 0
            count += 1
            named += len(rows)
    return count, named


def minimax_controls():
    def histogram(options):
        return tuple(sorted(Counter(options).items()))
    values = {rot: tuple(loss(oriented_cell(SCOPES, FAR, rot), x) for x in range(64))
              for rot in ROTATIONS}
    @cache
    def choices(prior):
        return {histogram(values[rot][x] for rot in prior) for x in range(64)}
    @cache
    def terminal(p, q, threshold):
        return F(max(sum(c*d for a, c in left for b, d in right if a+b < threshold)
                     for left, right in product(choices(p), choices(q))), len(p)*len(q))
    @cache
    def best(p, q, depth, threshold):
        result = terminal(p, q, threshold)
        if depth == 0:
            return result
        for i, prior in enumerate((p, q)):
            for slot in range(3):
                subsets = [tuple(h for h in prior if h >> slot & 1 == b) for b in (0, 1)]
                if not all(subsets):
                    continue
                value = F(0)
                for subset in subsets:
                    post = (subset, q) if i == 0 else (p, subset)
                    value += F(len(subset), len(prior))*best(*post, depth-1, threshold)
                result = max(result, value)
        return result
    checks = 0
    for right in range(16):
        center = center_syndrome(SCOPES, right)
        for x in range(64):
            rows = oriented_cell(SCOPES, center, 0)
            missed = sum(((x & mask).bit_count() % 2) != b for mask, b in map(odd_equation, rows))
            assert missed == sum(loss(oriented_cell(SCOPES, center, h), x) for h in ROTATIONS)
            assert missed >= center.bit_count()
            checks += 1
        assert sorted(loss(oriented_cell(SCOPES, center, h), 0) for h in ROTATIONS) == [
            0, 0, 0, center.bit_count()]
    for depth, threshold in product(range(5), range(0, 9)):
        # Give each touched cell the most informative achievable result, zero loss.
        predicted = terminal(ROTATIONS if depth == 0 else (0,),
                             ROTATIONS if depth < 2 else (0,), threshold)
        assert best(ROTATIONS, ROTATIONS, depth, threshold) == predicted
    for cells in range(1, 10):
        n = 4*cells + cells - 1
        hits = sum(comb(cells, j)*3**(cells-j) for j in range(cells+1) if 32*j < 3*n)
        losses = Counter({0: 1})
        for _ in range(cells):
            losses = Counter({j: 3*losses[j] + losses[j-1] for j in range(max(losses)+2)})
        assert hits == sum(value for j, value in losses.items() if 32*j < 3*n)
    return checks, best.cache_info().currsize, 45, 9


def native_controls(rng):
    partitions = words = atoms = 0
    for dec, t in product((False, True), (F(1, 2), COLD)):
        h = thermal_table(dec, t)
        if t == COLD:
            assert all(b > 2*a for a, b in zip(h, h[1:]))
        cells = [oriented_cell(SCOPES, FAR, rot) for rot in (6, 3)]
        model = NativeCellChain(cells, 3, dec, t)
        assert model.rows == join_cells(cells, 3)
        # Direct contraction over both 6-bit cell words and the bridge's private source.
        left = {}
        right = {}
        for cell, table in zip(cells, (left, right)):
            for x in range(64):
                table[x] = prod(h[sum(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)] for row in cell)
        bridge_sum = {(u, v): sum(h[1-u+v+z] for z in (0, 1)) for u, v in product((0, 1), repeat=2)}
        # Group direct joint weights only by the two port bits after computing each cell weight.
        by_ports = Counter()
        for x, y in product(range(64), repeat=2):
            u, v = (x >> 2) & 1, (y >> 2) & 1
            by_ports[u, v] += left[x]*right[y]
        total = sum(mass*bridge_sum[pair] for pair, mass in by_ports.items())
        assert model.partition() == total * (1 << 10)
        atoms += 8192
        for _ in range(3):
            conditionals = []
            def record(options, weights, bits):
                weights = tuple(weights)
                chosen = exact_choice(options, weights, bits)
                conditionals.append(F(weights[options.index(chosen)]) / sum(weights))
                return chosen
            with patch('sign_queries_for_odd_source_cells.exact_choice', record), \
                    patch('winding_at_signed_five_row_junctions.exact_choice', record):
                word = model.sample(rng)
            anchor, last, blocks = print_native(model.rows, dec)
            assert set(word) == set(range(1, last+1))
            actual_loss = 0
            for i, block in enumerate(blocks):
                values = sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in block)
                failed = int(not any(word[abs(v)] ^ (v < 0) for v in model.rows[i]))
                assert values >= failed
                actual_loss += values
            generated_probability = prod(conditionals) / (1 << (len(model.rows)+1))
            assert generated_probability == t**actual_loss / model.partition()
            words += 1
        partitions += 1
    return partitions, atoms, words


def information_controls():
    checks = 0
    for k in range(1, 6):
        d = 2*k
        for read in range(d+1):
            # Read the first coordinates, guess zeros elsewhere. Compare the exact ball budget.
            for radius in range(d+1):
                hits = sum((x >> read).bit_count() <= radius for x in range(1 << d))
                assert hits <= (1 << read) * sum(comb(d, j) for j in range(radius+1))
                checks += 1
    # At error rate 2^-16 the binary entropy is at most 18/65536.
    assert 2*F(18, 65536) < F(1, 1024)
    return checks


if __name__ == '__main__':
    rng = Random(639701)
    print("Read budgets on actual signings and scored named clauses", read_controls(rng))
    print("Literal rotation means, adaptive query states, minimax values and binomial controls",
          minimax_controls())
    print("Native partitions, complete source atoms and full microscopic draws", native_controls(rng))
    print("Binary transcript and Hamming-ball counts", information_controls())
