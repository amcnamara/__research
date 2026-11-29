"""Literal forward order, anonymous reference seams, and original XOR elimination."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from check_recover_old_clauses_from_robust_reprints import print_rows
from counting_logic_through_reference_hubs import (
    expand_base, four_corners, literal_template_scores, minimum_hub_positions, old_xor_word,
    probe_native, received_probe, reference_marks, reference_side, xor_energy_on_promise,
)
from native_reprint_of_robust_matching_losses import raw_parity_rows, reprinted_clauses
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links


def source_pair(rhs, aligned=False):
    return expand_base([((1,2,3), b) for b in rhs],aligned)


def reverse_colors(side):
    return [(a,b,14-color) for a,b,color in colored_links(side)]


def numbered_probe(lift):
    occurrences = lift.occurrences[0]
    q = isqrt(len(lift.hubs[0]))
    degree = Counter()
    for a,b,_ in colored_links(q):
        if a!=b:
            degree[a] += 1
            degree[b] += 1
    places = [i for i in range(q*q) if degree[i]==4]
    assert places == minimum_hub_positions(q)
    modules = [occurrences[i] for i in places if i<len(occurrences)]
    return len(places),len(modules),sum(lift.gates[m//6][0]==lift.gates[m//6][1] for m in modules)


def raw_case(rhs, aligned, seed):
    old = source_pair(rhs,aligned)
    lift = RobustMatchingLift(old,13,reference_links=reverse_colors if seed%2 else colored_links)
    names = list(range(1,2*lift.fibers+1))
    Random(seed).shuffle(names)
    scopes = {tuple(sorted(names[u-1] for u in row)) for row,_ in raw_parity_rows(lift)}
    source, result = received_probe(scopes,76*len(scopes),19)
    assert result == numbered_probe(lift) == literal_template_scores(rhs,aligned)
    lo,hi,word = xor_energy_on_promise(source)
    assert (word is not None) == (len(set(rhs))==1)
    assert 0 <= lo <= hi and hi-lo < Fraction(2,1<<26)
    return len(scopes),result,word is not None


def signed_print(rhs,decorated,seed):
    old = source_pair(rhs)
    lift = RobustMatchingLift(old,13,reference_links=reverse_colors)
    source,score = probe_native(print_rows(reprinted_clauses(lift),2*lift.fibers,decorated,seed))
    assert score==numbered_probe(lift)==literal_template_scores(rhs)
    assert source.gates == 112*len(rhs)
    lo,hi,word = xor_energy_on_promise(source)
    assert (word is not None)==(len(set(rhs))==1) and hi-lo < Fraction(2,1<<26)
    return source.printed_rows,score,word is not None


def template_checks():
    a,b = (reference_marks(four_corners((1,2,3),s)) for s in (0,1))
    assert len(a)==len(b)==36 and sum(a)==sum(b)==12 and a[0]!=b[0]
    labels = []
    for n in range(1,8):
        for charges in product((0,1),repeat=n):
            for aligned in (False,True):
                old = source_pair(charges,aligned)
                flags = reference_marks(old)
                places = minimum_hub_positions(reference_side(n))
                seen = [flags[p] for p in places if p<len(flags)]
                assert len(flags)==288*n
                assert (len(places),len(seen),sum(seen))==literal_template_scores(charges,aligned)
                if aligned:
                    assert flags==reference_marks(source_pair((0,)*n))
                labels.append(len(flags))
    # Row-wise gauge order changes the entire named layout only by the old-site swap on one equation.
    a,b = (RobustMatchingLift(source_pair((s,),True),13) for s in (0,1))
    assert a.base == b.base and a.modules == b.modules
    return sum(labels),len(a.base)


def large_positions():
    rng = Random(93172)
    tested = 0
    for side in range(5,2001):
        d = minimum_hub_positions(side)
        assert len(d)==(9 if side%2 else 4)
        if side>1150:
            assert [p for p in d if p<288]==[0]
        tested += len(d)
    times = 0
    for n in (5000,5021,7100,8365,11111,17189,20117):
        marks = minimum_hub_positions(reference_side(n))
        protected = {p//288 for p in marks if p<288*n}
        assert len(protected)<=9 and 0 in protected
        yes = literal_template_scores([0]*n)
        for _ in range(9):
            rhs = [rng.getrandbits(1) if i not in protected else int(i==0) for i in range(n)]
            assert literal_template_scores(rhs)[2]==yes[2]+1
            assert literal_template_scores(rhs,True)==yes
            times += 1
    assert reference_side(11)==57 and 57%11!=0
    return tested,times


def elimination():
    rng = Random(147852)
    checked = 0
    for _ in range(40):
        base = [(tuple(rng.sample((1,2,3,4),3)),rng.getrandbits(1)) for _ in range(rng.randint(1,12))]
        old = expand_base(base, rng.getrandbits(1))
        word = old_xor_word(old)
        names = sorted({abs(x) for c in old for x in c})
        actual = False
        for bits in product((0,1),repeat=len(names)):
            trial = dict(zip(names,bits))
            actual |= all(any(trial[abs(x)]^(x<0) for x in c) for c in old)
            checked += 1
        assert (word is not None)==actual
    try:
        old_xor_word([(1,2,3)])
    except ValueError:
        pass
    else:
        raise AssertionError("a lone ordinary corner is outside this family")
    return checked


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--microscopic',choices=('isomorphic','gap'))
    args = p.parse_args()
    if args.microscopic:
        pair = [(0,), (1,)] if args.microscopic=='isomorphic' else [(0,0),(1,0)]
        for d in (False,True):
            for rhs in pair:
                print('Complete signed print, RHS, decoration and recovered degree-four count',
                      rhs,d,signed_print(rhs,d,723+19*d+rhs[0]),flush=True)
    else:
        print('Literal reference positions, completely synchronized named base groups',template_checks(),flush=True)
        print('Exceptional grid vertices and protected RHS comparisons',large_positions(),flush=True)
        print('Enumerated old assignments for the Gaussian control',elimination(),flush=True)
        for i,(rhs,aligned) in enumerate([((0,),False),((1,),False),((1,),True),((0,0),False),((1,0),False)]):
            print('Anonymous raw triples and recovered counts',rhs,aligned,raw_case(rhs,aligned,562+i),flush=True)
