"""Reconstruct native matching blocks, clear literal words and count actual empty-cell births."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_quiet_clone_flips import canonical
from failed_clause_walk_on_paired_expander_sites import frontend, oriented_graph
from matched_cell_renewals_in_the_split_walk import MatchedCells, observed_renewals
from site_weights_for_the_split_walk import core_p, core_q
from walking_after_mandatory_occurrence_splitting import SplitRows


def tables(model, cells, site):
    names = [v+1 for v, h in enumerate(cells.cell) if h == site]
    relative = {v: j for j, v in enumerate(names)}
    old = sorted(name for name, fiber in model.fibers.items() if fiber[0] in relative)
    masks = [sum(1 << relative[v] for v in model.fibers[name]) for name in old]
    core_mask = sum(1 << relative[v] for v in names if cells.core[v-1])
    dummy_mask = masks[-1]
    rows = []
    for j in cells.internal[site]:
        row = model.effective[j]
        support = sum(1 << relative[abs(v)] for v in row)
        corner = sum(1 << relative[-v] for v in row if v < 0)
        rows.append((support, corner, corner & -corner))
    return masks, core_mask, dummy_mask, rows


def clear(word, rows):
    original = word
    steps = 0
    while True:
        for support, corner, mark in rows:
            if word & support == corner:
                assert word & mark
                word ^= mark
                steps += 1
                break
        else:
            break
    assert steps <= 48 and (word | original) == original
    return word, steps


def local_resets():
    counts = [0, 0, 0]
    rng = Random(46743)
    for k in (4, 7, 16):
        model = SplitRows(frontend(k, oriented_graph(k, rng)))
        cells = MatchedCells(model, k)
        for site in range(k):
            masks, core, dummy, rows = tables(model, cells, site)
            assert len(masks) == 7 and core.bit_count() == 26 and dummy.bit_count() == 6
            for choices in product(range(2), repeat=7):
                word = sum(occupied*mask for occupied, mask in zip(choices, masks))
                satisfied = all(word & support != corner for support, corner, _ in rows)
                assert satisfied == (word == 0 or word == dummy)
                counts[0] += 1
            for _ in range(64):
                word = rng.getrandbits(48)
                final, steps = clear(word, rows)
                assert not final & core and final in (0, dummy)
                counts[1] += 1
                counts[2] += steps
    assert F(11, 4)**51 < 2**75
    assert MatchedCells.reset_floor() > F(1, 2**307)
    return tuple(counts)


def sparse_and_flux_bounds():
    # Geometric per-level occupation bounds for every nearest-neighbor walk with
    # upward conditional probability at most 1/2 and forced downward move at 16.
    for level in range(1, 17):
        for h in range(1, level):
            assert F(h, level) == (F(h-1, level)+F(h+1, level))/2
        escape = F(1, level)*(1 if level == 16 else F(1, 2))
        assert 1/escape <= 2*level
    assert F(3, 2)*256+3*(16+16)+F(27, 2) == F(987, 2)
    for beta in (F(1, 2), F(1, 8), F(1, 100)):
        rounds = 0
        while 2**rounds < 200/beta:
            rounds += 1
        time = 987*rounds
        assert F(1, 2**rounds) <= beta/200 and time > 0
        assert (29+17)*beta/100 < beta
    allowance = F(2193, 4)
    count = 0
    for tail, left, right in product(range(1, 8), range(6), range(6)):
        changes = (core_p(tail-1)-core_p(tail),
                   core_q(left+1, 1)-core_q(left, 1)-allowance,
                   core_q(right+1, 1)-core_q(right, 1)-allowance)
        assert sum(changes)/3 <= -1
        count += 1
    # (Q change, P change, PQ head, QP head, P-pin deletion) at each of three marks.
    zero = (0, 0, 0, 0, 0)
    pq = [(0, -1, 0, 0, 0), (1, 0, 1, 0, 0), (1, 0, 1, 0, 0)]
    qp = [(-1, 0, 0, 0, 0), (0, 1, 0, 1, 0), (0, 1, 0, 1, 0)]
    for choices in (pq, qp, [(0, -1, 0, 0, 1), zero, zero],
                    [(-1, 0, 0, 0, 0), (1, 0, 0, 0, 0), zero],
                    [(0, -1, 0, 0, 0), (0, 1, 0, 0, 0), zero], [zero]*3):
        assert sum(2*q-2*a+u for q, _, a, u, _ in choices) == 0
        assert sum(2*p-2*u+a+2*c for _, p, a, u, c in choices) == 0
    return 16, 3, count, 6


if __name__ == "__main__":
    print("coherent local words, random local words, literal deletions:", local_resets())
    print("guard levels, gaps, feedback price and native flow types:", sparse_and_flux_bounds())
    for k in (8, 16, 32, 64, 128):
        for seed in (731, 782):
            rng = Random(seed)
            model = SplitRows(frontend(k, oriented_graph(k, rng)))
            cells = MatchedCells(model, k)
            print("k/seed, steps, minimum loss/active cells, births/deaths, PQ/QP heads/pin deletes:",
                  k, seed, observed_renewals(model, cells, canonical(model, k), k, 1800, rng),
                  flush=True)
