"""Exhaustive local score extrema, literal stitch weights and complete transfer controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from random import Random
import sys

from check_winding_at_signed_five_row_junctions import conditional_atom
from near_optimal_binary_words_on_signed_sources import source_losses, stitch_copies
from parity_scores_at_five_row_junctions import COLD, thermal_table
from stitched_fano_source_transfer import FanoCutoffProposal, StitchedSourceLaw, fano_source
from two_literal_priorities_on_ordinary_covers import priority_pairs


def local_extrema():
    scopes, rows = fano_source()
    losses = source_losses(rows)
    perfect = {x for x in range(128) if not losses[x]}
    nonzero = perfect-{0}
    assert len(nonzero) == 7 and {x.bit_count() for x in nonzero} == {4}
    assert min(x for x in losses if x) == 11
    distances = [[min((x ^ v).bit_count() for v in target) for x in range(128)]
                 for target in (perfect, nonzero)]
    maxima, means = [Q(0)]*2, [Q(8)]*2
    geometries = set()
    prefixes = orders = 0
    for order in permutations(range(1, 8)):
        orders += 1
        masks = tuple(sorted(sum(1 << (v-1) for v in pair)
                             for pair in priority_pairs(scopes, order)))
        if masks in geometries:
            continue
        geometries.add(masks)
        scores = [sum(x & mask != mask for mask in masks) for x in range(128)]
        for cutoff in set(scores):
            states = [x for x, score in enumerate(scores) if score <= cutoff]
            for j, table in enumerate(distances):
                d = [table[x] for x in states]
                maxima[j] = max(maxima[j], Q(d.count(0), len(d)))
                means[j] = min(means[j], Q(sum(d), len(d)))
            prefixes += 1
    assert maxima == [Q(1, 8)]*2 and means == [Q(21, 16)]*2
    for y in nonzero:
        order = sorted(range(1, 8), key=lambda v: (y >> (v-1)) & 1)
        masks = [sum(1 << (v-1) for v in pair) for pair in priority_pairs(scopes, order)]
        support = {x for x in range(128) if sum(x & edge != edge for edge in masks) <= 1}
        assert support == {x for x in range(128) if x & y == y}
        assert Counter((x ^ y).bit_count() for x in support) == {0: 1, 1: 3, 2: 3, 3: 1}
    return orders, len(geometries), prefixes, nonzero


def native_cell_bounds(nonzero):
    _, rows = fano_source()
    spectra = []
    for x in range(128):
        t = [sum(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in rows]
        spectra.append(tuple(t.count(k) for k in range(4)))
    assert spectra[0] == (0, 105, 0, 21)
    assert {spectra[x] for x in nonzero} == {(0, 93, 0, 33)}
    for dec in (False, True):
        hs = thermal_table(dec, COLD)
        scale = 36 if dec else 18
        assert hs[3] > 4*hs[1]
        assert scale*COLD <= hs[0] <= 8*scale*COLD
        assert all(scale <= w <= 8*scale for w in hs[1:])
    assert 777-24*1024 < -20001
    assert 7+3*(126*1024+1)-256*(11*1024-3) < -20001
    return len(spectra)


def value(bound):
    m, e = bound
    return Q(m << e) if e >= 0 else Q(m, 1 << -e)


def transfer_identities():
    _, base = fano_source()
    rows = stitch_copies(base, 2)
    within = [Counter() for _ in range(128)]
    for x in range(128):
        for row in rows[:len(base)-1]:
            within[x][sum(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)] += 1
    def read_stitch(x, y):
        return sum(((x if abs(v) <= 7 else y) >> ((abs(v)-1) % 7) & 1) ^ (v < 0)
                   for v in rows[len(base)-1])
    atoms = powers = draws = 0
    for dec in (False, True):
        law = StitchedSourceLaw(base, 6, 1, dec, Q(1, 2))
        lo, hi = law.bounds(30)
        cells = {key: prod(h**n for h, n in zip(law.h, counts))
                 for key, counts in law.counts.items()}
        for (x, b), w in cells.items():
            assert value(lo.cell[x, b]) <= w <= value(hi.cell[x, b])
        exact_matrix = [[sum(cells[x, b] for x in law.words[a]) for b in (0, 1)]
                        for a in (0, 1)]
        power = [[1, 0], [0, 1]]
        for length in range(7):
            for i, j in product(range(2), repeat=2):
                assert value(lo.suffix[length][i][j]) <= power[i][j] <= value(hi.suffix[length][i][j])
                powers += 1
            power = [[sum(exact_matrix[i][j]*power[j][b] for j in (0, 1)) for b in (0, 1)]
                     for i in (0, 1)]
        unstitched = [prod(law.h[i]**count for i, count in counts.items()) for counts in within]
        total = 0
        for x, y in product(range(128), repeat=2):
            literal = unstitched[x]*unstitched[y]*law.h[read_stitch(x, y)]*law.h[read_stitch(y, x)]
            assert literal == cells[x, (y >> 2) & 1]*cells[y, (x >> 2) & 1]
            total += literal
            atoms += 1
        assert total == sum(exact_matrix[a][b]*exact_matrix[b][a] for a, b in product(range(2), repeat=2))
        for length in (1, 2, 4):
            rng = Random(4221+length+dec)
            tiny = StitchedSourceLaw(base, length, 1, dec, Q(1, 2))
            full = tiny.sample_full(rng)
            sources = {i: full[i] for i in range(1, 7*length+1)}
            conditional_atom(stitch_copies(base, length), sources, full, dec, Q(1, 2))
            draws += 1
        # Force the first approximate uniform interval to straddle the exact cut 1/3.
        class StraddlingMark:
            calls = 0

            def getrandbits(self, k):
                self.calls += 1
                return (1 << k)//3 if self.calls == 1 else 0

        mark = StraddlingMark()
        assert law._draw_index(lambda _: [(1, 0), (2, 0)], mark) == 0 and mark.calls == 2
    return atoms, powers, draws


def registered_sources(nonzero, full_control):
    lengths = (2, 17, 129)
    samples = edits = 0
    actual_sizes = []
    for dec in (False, True):
        rng = Random(928+int(dec))
        for m in lengths:
            proposal = FanoCutoffProposal(m, decorated=dec)
            for _ in range(4):
                assert all(x in nonzero for x in proposal.target.sample_blocks(rng))
                samples += m
            for cap in (0, m, (8*m+4)//5, 7*m):
                seed = rng.getrandbits(56)
                desired = proposal.target.sample_blocks(Random(seed))
                edited = proposal.sample_blocks(cap, Random(seed))
                if edited != desired:
                    assert sum((x ^ y).bit_count() for x, y in zip(edited, desired)) > cap
                edits += 1
            assert len(proposal.pooled_blocks(2, rng)) == m
        if full_control:
            full = FanoCutoffProposal(2, decorated=dec).target.sample_full(rng)
            expected = 15+(10+3*int(dec))*126*1024*2
            assert len(full) == max(full) == expected and min(full) == 1
            assert all(v in (0, 1) for v in full.values())
            actual_sizes.append(len(full))
            del full
    return samples, edits, actual_sizes


if __name__ == "__main__":
    orders, shapes, prefixes, nonzero = local_extrema()
    print("Orders, distinct projections, tested sublevels and native cell spectra",
          orders, shapes, prefixes, native_cell_bounds(nonzero), flush=True)
    print("Stitched pair atoms, exact transfer power enclosures and named conditional draws",
          transfer_identities(), flush=True)
    print("Registered source cells, hard edit controls and complete registered word sizes",
          registered_sources(nonzero, "--registered-full" in sys.argv[1:]), flush=True)
