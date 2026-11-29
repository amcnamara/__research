"""Exact packed score and addressed native words on the original-degree cyclic control."""

from collections import Counter
from fractions import Fraction as F
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from equality_sign_queries import rank
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from one_marked_row_comparison_at_every_lifted_pivot import MarkedComparisons, row_marks
from scoring_one_affine_sweep_on_full_degree_cyclic_four_sets import (
    CyclicFourSetPrint, IndexedNativeDraw, open_positions,
)


def geometric_gaps():
    class FixedPrefix:
        def __init__(self, index):
            self.index = index

        def getrandbits(self, k):
            assert k == 48
            return (2*self.index+1) << 39

    counts = Counter(next(open_positions(8, F(1, 2), FixedPrefix(i)), 8) for i in range(256))
    assert counts == {k: 1 << max(7-k, 0) for k in range(9)}
    return counts


def full_small():
    rng = Random(4357)
    scores = clauses = names = signs = 0
    for width, orbits in ((7, 4), (9, 6), (11, 8)):
        model = CyclicFourSetPrint(width, orbits)
        rows = [r for o in range(orbits) for j in range(width) for r in model.star(o, j)]
        pivots = {abs(row[0]) for row in rows}
        tags = row_marks(rows, compiled=True, designation=pivots)
        checks = MarkedComparisons(rows, tags, pivots)
        assert len({a for a, _ in checks.ordered}) == model.pivots
        directions = Counter(a for _, i, j in rows for a in (i, j))
        for name in range(1, 15*width+1):
            assert directions[name] == directions[-name] == model.degree//2
            signs += 1
        for t in range(16):
            active, *passive = [rng.getrandbits(width) for _ in range(15)]
            result = model.score(active, passive)
            exterior = {1+p*width+j: (w >> j) & 1 for p, w in enumerate([active, *passive])
                        for j in range(width)}
            raw = optimal_word(rows, exterior)
            assert result.ordinary == literal_score(rows, raw)
            assert result.marked == sum(checks.profile(raw).values())
            scores += len(rows)
            if t > 0:
                continue
            for decorated in (False, True):
                indexed = IndexedNativeDraw(model, active, passive, decorated)
                full = lift_named_word(rows, raw, decorated)
                _, _, blocks = print_native(rows, decorated)
                assert max(full) == indexed.name_count
                assert all(indexed.value(i) == value for i, value in full.items())
                names += len(full)
                for i, row in enumerate(row for block in blocks for row in block):
                    assert indexed.clause(i) == row
                    clauses += 1
    return scores, clauses, names, signs


def original_runs():
    model = CyclicFourSetPrint(293, 3571320//4)
    assert model.pivots == 261599190
    draws = []
    literals = 0
    for seed in (314, 315, 316, 317):
        rng = Random(seed)
        before, after, passive, stats = model.draw(rng)
        result = model.score(after, passive)
        modes = [0, model.full, before, model.full^before]
        assert stats[2] == model.width-2 and after in modes
        assert (result.marked == 2) == (after in (0, model.full))
        # A short collection of nonexceptional full rows verifies ambient mark rank n-1.
        assert rank(model.mask(o, i) for o in (2, 3, 4) for i in range(model.width)) == model.width-1
        for decorated in (False, True):
            indexed = IndexedNativeDraw(model, after, passive, decorated)
            for _ in range(32):
                pivot = rng.randrange(model.pivots)
                old, bit = indexed.owned_star(pivot)
                for j, (p, i, h) in enumerate(old):
                    target = int(bit == (p < 0) and indexed.value(abs(i)) == (i < 0)
                                 and indexed.value(abs(h)) == (h < 0))
                    first = len(indexed.template)*(30*pivot+j)
                    actual = sum(all(indexed.value(abs(v)) == (v < 0)
                                     for v in indexed.clause(first+r)) for r in range(len(indexed.template)))
                    assert actual == target
                    literals += len(indexed.template)
        draws.append((seed, stats, modes.index(after), result.marked, result.ordinary,
                      32*result.ordinary < 90*model.pivots))
    assert [v[-1] for v in draws] == [False, False, True, False]
    return draws, literals, (570*model.pivots, 750*model.pivots)


if __name__ == "__main__":
    print("Exact first-gap histogram", geometric_gaps(), flush=True)
    print("Literal old scores, all indexed clauses and bits, sign-balanced sites", full_small(), flush=True)
    print("Original-degree sweeps, literal native spot scores and full print sizes", original_runs())
