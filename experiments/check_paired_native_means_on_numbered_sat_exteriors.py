"""Replay the paired exterior rounding from signed native clauses and audit its local prices."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_charged_cycles_on_folded_numbered_sat_banks import mixed_trap, printed_rows
from check_ordered_connected_words_from_weighted_signed_cuts import split_clone
from connected_five_clause_folded_sat_fixture import numbered_rows, path_inventory
from fixing_numbered_sat_exteriors_by_the_paired_native_mean import (
    SCALE, count_shapes, numbered_exterior_roundings, paired_conditional_numbered,
    paired_price, round_exterior,
)
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word
from retained_folded_cycles_with_incompatible_sat_banks import three_bank_trap


def loss_at(shape, word, flip):
    return min(sum(all(word[abs(v)] == ((v < 0) ^ flip) for v in row) for row in bank)
               for bank in shape)


def price_controls():
    shape = (((1,-2),(3,4)), ((-5,-6),(7,-8)))
    checked = 0
    for prefix in product((None,0,1),repeat=8):
        pins = {i:b for i,b in enumerate(prefix,1) if b is not None}
        free = [i for i in range(1,9) if i not in pins]
        total = 0
        for bits in product((0,1),repeat=len(free)):
            word = pins | dict(zip(free,bits))
            total += loss_at(shape,word,0) + loss_at(shape,word,1)
        assert paired_price(shape,pins) * (1 << len(free)) == SCALE * total
        checked += 1
    # A tied final row is doubly false in one word despite having a private mate.
    tie = (((1,-2),),((3,4),))
    fit = round_exterior(Counter({tie:1}))
    assert fit.costs == (0,0) and fit.remainder_bound == 0
    assert fit.word[3] == fit.word[4] == 0
    rng = Random(18929)
    for trial in range(160):
        shapes = Counter()
        for j in range(2 + trial%5):
            sites = rng.sample(range(1,14),8)
            signed = [v if rng.randrange(2) else -v for v in sites]
            edges = list(zip(signed[::2],signed[1::2]))
            shapes[(tuple(edges[:2]),tuple(edges[2:]))] += rng.randrange(1,7)
        fit = round_exterior(shapes)
        assert max(fit.costs) <= fit.remainder_bound
        assert fit.initial - fit.gain == sum(fit.costs)
    return checked, 160


def verify_words(printed, words, costs):
    sites = {abs(v) for clause in printed for v in clause}
    for word, cost in zip(words,costs,strict=True):
        assert word.keys() == sites and set(word.values()) <= {0,1}
        assert sum(not any(word[abs(v)] ^ (v<0) for v in row) for row in printed) == cost


def planted_stars(seed=9517):
    """The zero exterior opposes every row of one bank at each of the 64 pivots."""
    rng = Random(seed)
    ids = list(range(1,61))
    stars = {}
    for pivot in range(61,125):
        rng.shuffle(ids)
        good = rng.randrange(2)
        star = []
        for j in range(30):
            a,b = ids[2*j:2*j+2]
            first = rng.randrange(2)
            second = first ^ ((j//15) == good)
            star.append((pivot if j < 15 else -pivot, -a if first else a, -b if second else b))
        stars[pivot] = star
    return stars


def align_orientations(stars):
    coordinates = {v:(v,0) for v in range(1,61)}
    fit = round_exterior(count_shapes(stars,coordinates))
    aligned = {}
    swaps = 0
    for pivot, star in stars.items():
        banks = tuple(tuple((a,b) for p,a,b in star if (p<0) == sign) for sign in (0,1))
        swap = loss_at(banks,fit.word,0) < loss_at(banks,fit.word,1)
        swaps += swap
        aligned[pivot] = [(p,-a,-b) if swap else (p,a,b) for p,a,b in star]
    after = round_exterior(count_shapes(aligned,coordinates))
    assert fit.word == after.word and fit.gain == after.gain and fit.ties == after.ties
    return aligned, swaps, fit.costs, after.costs


def connected_alignment(cells, aligned):
    """Join doubled blocks by four anchor flips, neutral to both shared site bits."""
    frames = []
    for i in range(cells):
        for star in aligned.values():
            signed = tuple((1 if v>0 else -1)*(60*i+abs(v)) for _,a,b in star for v in (a,b))
            frames.extend((signed,signed))
    fresh = 60*cells+1
    for i in range(cells-1):
        a,b = 60*i+1, 60*(i+1)+1
        for sa,sb in product((1,-1),repeat=2):
            # All other pairs are private to this link and opposed at the zero exterior.
            rest = tuple((1 if j%2 == 0 else -1)*(fresh+j) for j in range(58))
            frames.append((sa*a,sb*b,*rest))
        fresh += 58
    return numbered_rows(tuple((f,1) for f in frames), 1)


def audit_case(rows, expected=None, *, perfect_zero=False):
    results = []
    for decorated in (False,True):
        printed = printed_rows(rows,decorated)
        trials = list(numbered_exterior_roundings(printed))
        for t in trials:
            verify_words(printed,t.words,t.costs)
            assert t.rounding.initial == t.rounding.gain + sum(t.costs)
            if expected is not None:
                assert t.costs == expected, (t.length,t.costs,expected)
        best = paired_conditional_numbered(printed)
        verify_words(printed,best.words,best.costs)
        assert (max(best.costs),sum(best.costs)) == min((max(t.costs),sum(t.costs)) for t in trials)
        if perfect_zero:
            source,dec = record_from_native(printed)
            stars = {s.pivot:source.rows[30*j:30*j+30] for j,s in enumerate(source.stars)}
            sites = {abs(v) for row in source.rows for v in row[1:]}
            physical = {abs(v):abs(v) for row in printed for v in row}
            for bit in (0,1):
                word,cost = complete_literal_word(printed,source.rows,dec,physical,stars,dict.fromkeys(sites,bit))
                assert cost == 0
                verify_words(printed,(word,),(cost,))
        results.append((len(printed),[(t.length,t.costs,t.rounding.remainder_bound,len(t.rounding.word),
                                       t.rounding.ties) for t in trials],best.length))
    return results


def supported_cases():
    for tag,rows in (("P120",three_bank_trap(4,heavy=4,copies=2)[1]),
                     ("P140",mixed_trap(2,32,1)), ("P284",mixed_trap(4,32,1))):
        result = audit_case(rows,(0,0))
        print(tag,result,flush=True)
    raw = numbered_rows(path_inventory(2,3,seed=7411),4)
    clone, distinct = split_clone(raw)
    result = audit_case(clone)
    assert set(t[3] for t in result[0][1]) == {135,136}
    print("Split physical clone",distinct,result,flush=True)


def alignment_cases():
    stars = planted_stars()
    aligned,swaps,before,after = align_orientations(stars)
    assert before == (147,140) and after == (190,97)
    print("Same paired gains, changed single-word losses",swaps,before,after,flush=True)
    for name,case,expected in (("initial",stars,before),("aligned",aligned,after)):
        result = audit_case(tuple(row for star in case.values() for row in star),expected,perfect_zero=True)
        print(name,result,flush=True)
    result = audit_case(tuple(connected_alignment(2,aligned)),(760,388),perfect_zero=True)
    print("Connected bounded-degree alignment",result,flush=True)


if __name__ == "__main__":
    print("Exact general partial prices, signed-mate and tie controls",price_controls(),flush=True)
    supported_cases()
    alignment_cases()
