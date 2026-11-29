"""Literal boundary counts, growing counterexamples, exact seeds and native row scores."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

from check_componentwise_pinned_quaternary_trials import native_check
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from quadratic_toss_product_contests import QuadraticProductMenu
from recovering_quaternary_addition_from_signed_packets import DIGITS, signed_packet
from sampling_quaternary_additions_with_repeated_registers import BoundaryTrial, RepeatedQuaternaryLaw


def cell(size=4, seed=0):
    template_rng = Random(seed)
    edges = cycle_matching(size)
    crossed = {e for e in range(len(edges)) if template_rng.getrandbits(1)}
    return make_rows(edges, crossed, template_rng, general=True)


def joined_cells(sites, cells, rng):
    """Identify specified raw pairs and put one open accumulator through all repeated sites."""
    registers = tuple((2*i+1,2*i+2) for i in range(2*sites+1))
    last = 2*len(registers)
    rows = []
    for template, identifications in cells:
        old_names = sorted({abs(x) for row in template for x in row})
        names = {old: new for edge,site in identifications
                 for old,new in zip((2*edge+1,2*edge+2),registers[site])}
        for old in old_names:
            if old not in names:
                last += 1
                names[old] = last
        rows.extend(tuple(names[abs(x)] * (1 if x>0 else -1) for x in row) for row in template)
    for site in range(sites):
        (_,packet),last = signed_packet(registers, (sites+site, site, sites+site+1), (DIGITS,)*3, last)
        rows.extend(packet)
    rows = [tuple(rng.sample(row,3)) for row in rows]
    rng.shuffle(rows)
    return tuple(rows), registers[:sites], last


def joined_copies(sites, copies, rng):
    template = cell()
    return joined_cells(sites, [(template, [(0,site)]) for site in range(sites) for _ in range(copies)], rng)


def frame_source(scopes, *, bad=False):
    regs = tuple((2*i+1,2*i+2) for i in range(1+max(max(row) for row in scopes)))
    last = 2*len(regs)
    rows = []
    for i, scope in enumerate(scopes):
        output = (1,2,3,0) if bad and i == 0 else DIGITS
        (_,group),last = signed_packet(regs, scope, (DIGITS,DIGITS,output), last)
        rows.extend(group)
    rng = Random(149)
    rows = [tuple(rng.sample(row,3)) for row in rows]
    rng.shuffle(rows)
    return tuple(rows)


def raw_check(scopes, bad=False):
    rows = frame_source(scopes,bad=bad)
    law = RepeatedQuaternaryLaw(rows, names=max(abs(x) for row in rows for x in row)+2)
    names = 1+max(max(row) for row in scopes)
    answers = []
    for digits in product(DIGITS,repeat=names):
        if all((digits[a]+digits[b]-digits[c]-(bad and i==0)) % 4 == 0
               for i,(a,b,c) in enumerate(scopes)):
            answers.append(digits)
    assert bool(answers) == law.nonempty
    if not answers:
        assert law.witness() is None and law.relative_named_count(F(1,2),1) == 0
        try:
            law.draw(Random(0))
        except ValueError:
            return 0
        raise AssertionError("empty source returned a witness")
    masks = literal_masks(rows)
    assert not loss(masks, law.witness())
    for _ in range(6):
        assert not loss(masks,law.draw(Random(920+_)))
    assert law.relative_named_count(F(1,2),1,rng=Random(734)) == 4*len(answers)
    words = list(law.witnesses())
    assert len(set(words)) == len(words) == 4*len(answers)
    assert all(not loss(masks,w) for w in words)
    assert law.witness(excluded=words[:-1]) == words[-1] and law.witness(excluded=words) is None
    return len(answers)


def factor_exact(chart):
    seeds = tuple(product(DIGITS, repeat=len(chart.piece.tree.chords)))
    passing = [chart.from_seed(seed) for seed in seeds]
    assignments = {tuple(sorted(word.items())) for word in passing if word is not None}
    assert sum(word is not None for word in passing) == len(assignments)
    return F(len(assignments),len(seeds))


def piece_tests():
    rng = Random(640)
    scores = checked = draws = 0
    fixture_counts = (4,4,6,2)
    for sites,copies in ((1,1), (1,3), (4,1), (3,2), (24,1), (1,7), (1,40)):
        rows, highs, width = joined_copies(sites,copies,rng)
        law = RepeatedQuaternaryLaw(rows,names=width+2)
        high_ids = [law.registers.index(pair) for pair in highs]
        assert set(high_ids) == set(law.repeated)
        assert all(len(law.uses[e]) == 2*copies+1 for e in high_ids)
        assert len(law.clusters) == sites and max(len(c.registers) for c in law.clusters) == 1
        opened, = (piece for piece in law.pieces if piece.open)
        assert len(opened.tree.chords) == 1 and set(opened.boundary) == set(high_ids)
        total = law.seed_count
        for cluster in law.clusters:
            assert len(cluster.pieces) == copies and cluster.words == [(i,) for i in DIGITS]
            weights = []
            for (digit,), charts in zip(cluster.words, cluster.rows):
                factors = [factor_exact(chart) for chart in charts]
                assert factors == [F(fixture_counts[digit],16)]*copies
                weights.append(prod(factors))
                checked += 16*len(charts)
            total *= sum(weights)
        assert total == 4*4*sum(w**copies for w in fixture_counts)**sites
        for h in (dict.fromkeys(high_ids,0), {e:rng.randrange(4) for e in high_ids}):
            assert factor_exact(BoundaryTrial(opened,h)) == 1
        if copies <= 3:
            masks = literal_masks(rows)
            witness = law.witness()
            assert witness == law.witness() and not loss(masks,witness)
            for rep in range(6):
                w = law.draw(rng)
                assert not loss(masks,w)
                draws += 1
            if sites <= 4:
                scores += native_check(rows,w)
        if copies in (7,40):
            w = law.draw(rng)
            assert not loss(literal_masks(rows), w) and law.clusters[0].menu.orders
            assert isinstance(law.clusters[0].menu, QuadraticProductMenu)
            draws += 1
        if (sites,copies) == (1,1):
            estimate = law.relative_named_count(F(1,2),2,rng=rng)
            assert abs(estimate-total) < total/2
            counts = Counter()
            low,high = highs[0]
            for _ in range(2000):
                w = law.draw(rng)
                counts[((w>>(low-1))&1)+2*((w>>(high-1))&1)] += 1
            assert all(abs(F(counts[d],2000)-F(fixture_counts[d],16)) < F(1,25) for d in DIGITS)
            with patch("completing_balanced_physical_witnesses.balanced_full_sampler",
                       side_effect=lambda n,source,order,draw,**kw: (n,source,order,draw)) as entry:
                n,source,order,draw = law.physical_sampler(2)
                assert (n,source,order) == (width+2,rows,2) and not loss(masks,draw(rng))
                entry.assert_called_once()
    assert 4*sum(F(w,16)**2 for w in fixture_counts) == F(9,8)
    assert F(3,8)**40 < F(1,2**56)
    return checked, draws, scores


def joint_and_growing():
    rng = Random(42091)
    # Two jointly repeated coordinates on the same closed piece and one open path.
    from sampling_closed_quaternary_additions import ClosedQuaternaryLaw
    template = cell()
    original = ClosedQuaternaryLaw(template)
    histogram = Counter()
    for seed in product(DIGITS, repeat=len(original.chords)):
        values = original.tree_trial(seed)
        if values is not None:
            w = original.named_word(values)
            histogram[w&3,(w>>2)&3] += 1
    assert len(histogram) < 16 or any(histogram[a,b]*histogram[c,d] != histogram[a,d]*histogram[c,b]
                                     for a,b,c,d in product(DIGITS,repeat=4))
    rows,highs,width = joined_cells(2, [(template,[(0,0),(1,1)])]*2, rng)
    law = RepeatedQuaternaryLaw(rows)
    group, = law.clusters
    indexes = [group.registers.index(law.registers.index(pair)) for pair in highs]
    by_word = {tuple(word[j] for j in indexes): prod(factor_exact(c) for c in charts)
               for word,charts in zip(group.words,group.rows)}
    assert {w: law.seed_count*p for w,p in by_word.items()} == {w:4*h*h for w,h in histogram.items()}
    words = list(law.witnesses())
    visited = Counter((w&3,(w>>2)&3) for w in words)
    assert visited == {w:4*h*h for w,h in histogram.items()}
    assert len(set(words)) == len(words) and all(not loss(literal_masks(rows),w) for w in words)
    for _ in range(12):
        assert not loss(literal_masks(rows), law.draw(rng))
    # One connected closed chart has unbounded packet count after a high digit is removed.
    growing = []
    for size in (8,32,64):
        rows,highs,width = joined_cells(1,[(cell(size,309),[(0,0)])],rng)
        law = RepeatedQuaternaryLaw(rows)
        group, = law.clusters
        piece, = group.pieces
        assert len(piece.tree.vertices) == size and len(piece.tree.chords) == size//2
        assert all(not loss(literal_masks(rows),law.draw(rng)) for _ in range(4))
        growing.append((size,len(group.words)))
    return sorted(histogram.items()),len(words),growing


if __name__ == "__main__":
    fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    print("open, all-repeated and impossible literal counts",
          raw_check([(0,1,2),(0,3,4),(0,5,6)]),raw_check(fano),raw_check(fano,True),flush=True)
    print("closed seeds, growing named draws, native clause scores", piece_tests(),flush=True)
    print("joint chart, named count, connected residual packet sizes", joint_and_growing(),flush=True)
