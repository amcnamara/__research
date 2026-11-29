"""Score the positive-optimum cells, the general threshold oracle and both native printers."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

import networkx as nx

from capped_exterior_cost_profiles import EliminatedCosts, EnumeratedCosts
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from recovering_signed_five_row_paths import recover_printed_junctions
from resampling_whole_exterior_failures import WholeEventSystem, native_whole_word
from sampling_named_pivots_with_positive_component_ceilings import (
    PairedCornerCells, counts, native_corner_draw, quantile_ceilings,
)
from small_components_of_the_balanced_exterior import ExteriorComponents


def four_rows(a, b):
    return [(a, b), (-a, b), (a, -b), (-a, -b)]


def two_lost_rows():
    # Total optimum two on every pivot assignment. A paired component can lose both.
    rows = []
    fresh = 41
    for corner in range(16):
        for side, offset in enumerate((0, 4)):
            start = fresh+2*side
            group = four_rows(start, start+1)
            for i, (a, b) in enumerate(group):
                p = 1+offset+i
                rows.append((-p if corner >> i & 1 else p, a, b))
            rows.append((9+2*corner+side, start, fresh+4))
        fresh += 5
    return pad(rows, range(1, 41), fresh)


def cost_laws():
    rng = Random(8642)
    checked = 0
    for pairs in (2*four_rows(1, 2), four_rows(1, 2)+four_rows(3, 4)+[(1, 5), (5, 3)]):
        sites = sorted({abs(v) for row in pairs for v in row})
        for d in (0, 1, 2, 3):
            table = EnumeratedCosts(sites, pairs, d)
            program = EliminatedCosts(sites, pairs, 1, None, d)
            for _ in range(24):
                q = [F(rng.randrange(6), 5) for _ in pairs]
                assert table.probability(q) == program.probability(q)
                checked += 1
            for z in range(1 << len(pairs)):
                bits = [(z >> i) & 1 for i in range(len(pairs))]
                score, word = program.minimum(bits)
                assert score == table.costs[z]
                assert score == sum(a and all(word[abs(v)] == (v < 0) for v in row)
                                    for a, row in zip(bits, pairs))
                checked += 1
    return checked


def quantile_draws():
    rng = Random(16693)
    rows, _ = transformed(two_lost_rows(), rng)
    ceilings = quantile_ceilings(rows, table_limit=0, width=1)
    assert len(ceilings) == 16 and set(ceilings.values()) == {1}
    system = WholeEventSystem(rows, ceilings=ceilings, table_limit=0, width=1)
    assert set(len(v) for v in system.neighbors.values()) == {15}
    assert {f.mass for f in system.events.values()} == {F(1, 256)}
    calls = native = 0
    for _ in range(128):
        result = system.draw(rng, 200)
        assert result.loss == literal_score(rows, result.word) == 2
        calls += result.calls
    assert calls > 0
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        printed, _ = transformed([row for block in blocks for row in block], rng)
        source, _, _ = recover_printed_junctions(printed)
        received = quantile_ceilings(source, table_limit=10)
        result = native_whole_word(printed, rng, 200, ceilings=received)
        assert result.loss == literal_score(printed, result.word) == 2
        native += len(printed)
    return calls, 128*len(rows), native


def paired_rows(cells, q):
    width = 24*q
    fresh = cells*width+1
    rows = []
    connectors = []
    for cell in range(cells):
        spare = []
        for _ in range(15):
            up, down = four_rows(fresh, fresh+1), four_rows(fresh+2, fresh+3)
            fresh += 4
            for i in range(width):
                a, slot = divmod(i, 6*q)
                p = 1+cell*width+i
                rows.append((p, *up[a]))
                if slot < 4*q:
                    rows.append((-p, *down[slot//q]))
                else:
                    rows.append((-p, fresh, fresh+1))
                    if len(spare) < 2:
                        spare.append(fresh)
                    fresh += 2
        connectors.append(spare)
    redirect = {connectors[j][0]: connectors[j-1][1] for j in range(1, cells)}
    return [(p, redirect.get(a, a), redirect.get(b, b)) for p, a, b in rows]


def conditional_atoms():
    checked = 0
    for q in (1, 2, 4):
        d, n = q//4, 6*q
        A, total = sum(counts(n)[:d+1]), 1 << n
        norm = total**4-(total-A)**4
        patterns = [tuple(range(n+1))]*4
        weight = 0
        for sizes in product(*patterns):
            if min(sizes) > d:
                continue
            j = next(i for i, t in enumerate(sizes) if t <= d)
            first = F((total-A)**j*A*total**(3-j), norm)
            atom = first * F(1, (total-A)**j*A*total**(3-j))
            assert atom == F(1, norm)
            weight += prod(comb(n, t) for t in sizes)
            checked += 1
        assert weight == norm
        sparse_n = 2*q
        rejected = 2**(8*q)-(2**sparse_n-sum(counts(sparse_n)[:d+1]))**4
        assert F(rejected, norm) <= F(1, 2**(10*q))
        if q >= 2:
            g = F(norm, total**4)
            p = F(1, 2**(16*q))
            assert g**15+(1-p)**15 < 1
            x, y = 1-g/2, g/4
            assert 1-g < x*(1-y) and p < y*(1-x)
    return checked


def fair_price(q):
    def minimum_mean(n):
        tail = 1 << n
        weights = []
        for t in range(n):
            tail -= comb(n, t)
            weights.append(tail**4)
        return F(sum(weights), 2**(4*n))
    return minimum_mean(6*q)+minimum_mean(4*q)


def literal_cells():
    rng = Random(995)
    native = ordinary = draws = 0
    for k, q in ((1, 2), (2, 4), (4, 8), (1, 32)):
        rows, _ = transformed(paired_rows(k, q), rng)
        source = PairedCornerCells(rows)
        assert nx.is_connected(source.model.interaction) and len(source.cells) == k
        assert len(rows) == 720*q*k and sum(source.ceilings.values()) < F(3, 32)*len(rows)
        A = 2**(24*q)-(2**(6*q)-sum(counts(6*q)[:q//4+1]))**4
        B = 2**(8*q)-(2**(2*q)-sum(counts(2*q)[:q//4+1]))**4
        assert source.pivot_count() == (A-B)**k
        for i in range(7):
            result = source.draw(rng, optimum=(i == 0))
            assert literal_score(rows, result.word) == result.loss < F(3, 32)*len(rows)
            assert result.loss >= 15*q*k
            if i == 0:
                assert result.loss == 15*q*k == F(len(rows), 48)
            if q == 32:
                assert source.model.complete_pivots({p: result.word[p] for p in source.model.pivots}, 4)[0] == result.loss
            ordinary += len(rows)
            draws += 1
        if (k, q) == (2, 4):
            for decorated in (False, True):
                _, _, blocks = print_native(rows, decorated)
                printed, _ = transformed([row for block in blocks for row in block], rng)
                for optimum in (False, True):
                    chosen = native_corner_draw(printed, rng, optimum=optimum)
                    assert chosen.loss == literal_score(printed, chosen.word)
                    assert 15*q*k <= chosen.loss < F(3, 32)*len(rows)
                    if optimum:
                        assert chosen.loss == 15*q*k
                    native += len(printed)
    mean = fair_price(32)
    assert mean > F(147056, 1000)
    assert 2*(mean-144)**2/(24*32) > F(24, 1000)
    assert 256*(F(3, 32)-F(1, 48))-16 == F(8, 3)
    return draws, ordinary, native, round(float(mean), 9)


if __name__ == "__main__":
    print("Capped probabilities and exact optimum backtraces", cost_laws(), flush=True)
    print("Positive-quantile calls and literal ordinary and native scores", quantile_draws(), flush=True)
    print("Conditional fair activation count profiles", conditional_atoms(), flush=True)
    print("Dense cell draws, ordinary and native clauses, fair mean", literal_cells(), flush=True)
