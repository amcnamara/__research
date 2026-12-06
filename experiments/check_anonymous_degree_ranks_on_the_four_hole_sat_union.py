"""Compare pre-axis rank deletion, punctured parity, and the public native entries."""

from collections import Counter
from contextlib import ExitStack
from fractions import Fraction
from hashlib import sha256
from random import Random
from unittest.mock import patch

import check_punctured_union_labels_on_repeated_sat_scopes as source
import reading_folded_sat_domains_after_support_erasing_trims as retained
import reading_folded_sat_unions_by_ranked_bank_degrees as ranked
import reading_old_sat_signs_from_folded_transition_entropies as entropy
import reading_signed_counts_from_punctured_sat_banks as counted
import reading_union_labels_on_punctured_folded_sat_scopes as punctured
from check_unconditioned_three_occurrence_native_sources import literal_score


def parameter_checks():
    for u in range(4,9):
        d,q = 7**u,5**u
        size = 1 << (d-1)
        # The two upper endpoints of the possible interval identify the same u.
        for n in (size,q*size):
            assert ranked.complete_rank_parameters(n) == (u,d,q,size,q*q*(1 << (d-d//7)))
        for n in (size-1,q*size+1):
            try:
                ranked.complete_rank_parameters(n)
            except ValueError:
                pass
            else:
                raise AssertionError("a gap between two complete roster sizes was accepted")
        # An integer check on the Parseval charge from all collateral deletions.
        banks = 3**u*(1 << (1 << u))
        gamma = Fraction(2*banks*q*q,1 << (d//7))
        assert 4*q*d*gamma < Fraction(1,1 << 278)
    for n,u in ((0,4),(257,2),(257,4),(1,39_000_000_000)):
        try:
            ranked.complete_rank_parameters(n,u)
        except ValueError:
            continue
        raise AssertionError("a sparse roster entered the complete-law branch")


def original_chart():
    sites, local, truth, _, _, forbidden, raw, edge_count = source.translated_mask_chart()
    expected = {label for label,_ in truth}
    common = {label for label,x in truth if x not in forbidden}
    calls = Counter()
    earlier = punctured.enough_balanced_vertices

    def count_cut(old_sites,adjacency,removed,required):
        calls[len(removed)] += 1
        return earlier(old_sites,adjacency,removed,required)

    with patch.object(punctured,'enough_balanced_vertices',count_cut):
        original = punctured.union_patterns(sites,local,1,32,32)
    assert original == expected and len(original) == 16 and len(common) == 8
    assert calls == {0:62,1:4128}
    cut = ranked.ranked_bank_cut(sites,local,1)
    result,scans = ranked.fixed_cut_patterns(sites,local,cut.removed,32,32)
    uncut,old_scans = ranked.fixed_cut_patterns(sites,local,(),32,32)
    assert (cut.choices,scans,old_scans) == (((13,),(13,),(13,),(362,),(13,)),62,46)
    assert original == result and uncut == common and cut.removed == {13,362}
    assert ranked.fixed_cut_patterns(sites,local,{13},32,32)[0] == common
    assert ranked.fixed_cut_patterns(sites,local,{362},32,32)[0] == expected

    # Pooling the five queries misses the true shared name. Its alternative cut
    # still exposes the full union on this particular chart.
    pooled = [[sum((list(arms[b]) for arms in local),[]) for b in (0,1)]]
    wrong = ranked.ranked_bank_cut(sites,pooled,1)
    assert 362 not in wrong.removed
    assert wrong.removed == {2773}
    assert ranked.fixed_cut_patterns(sites,local,wrong.removed,32,32)[0] == expected
    no_crossing = ranked.ranked_bank_cut(sites,local[:3]+local[4:],1)
    assert no_crossing.removed == {13}
    assert ranked.fixed_cut_patterns(sites,local,no_crossing.removed,32,32)[0] == common
    # Individual query or bank renamings and arbitrary multiplicities leave the rank decision intact.
    rng = Random(877)
    altered = []
    for arms in local:
        new = []
        for arm in arms:
            new.append(list(arm)+[(b,a,h^1) for a,b,h in arm]+[(v,v,0) for v in sites])
        if rng.randrange(2):
            new.reverse()
        altered.extend((new,new))
    rng.shuffle(altered)
    assert ranked.ranked_bank_cut(sites,altered,1).removed == cut.removed
    # Removing a vertex may never make it a free, counted isolate.
    assert ranked.fixed_cut_patterns({1,2},[[[],[]]],{1},2,2) == (set(),2)
    print("Original four-hole chart",len(sites),"names",raw,"raw records",edge_count,
          "distinct bank records; old deletion scans",dict(calls),"ranked",scans,"removed",sorted(cut.removed),
          "uncut patterns",len(uncut),"ranked patterns",len(result),"pooled choice",sorted(wrong.removed),flush=True)


def raw_comparisons():
    stats = []
    stages = ((punctured,'named_two_sat'), (retained,'remove_indices'),
              (punctured,'punctured_domain_relations'), (counted,'oriented_alias_classes'),
              (entropy,'entropy_occurrence_counts'), (ranked,'ranked_domain_relations'))

    def read(printed, prior):
        digest = sha256(''.join(f'{a} {b} {c}\n' for a,b,c in printed).encode()).hexdigest()
        results = []
        for fn in (prior,lambda p:entropy.entropy_weighted_numbered_word(p,4),
                             lambda p:ranked.ranked_union_numbered_word(p,4)):
            with ExitStack() as stack:
                monitors = [stack.enter_context(patch.object(m,n,wraps=getattr(m,n))) for m,n in stages]
                word,loss = fn(printed)
            assert loss == literal_score(printed,word)
            results.append((loss,tuple(m.call_count for m in monitors)))
        stats.append((len(printed),digest,tuple(results)))
        return word,loss

    old = source.supported_native
    def capture(*args,extra_reader,**kwargs):
        return old(*args,extra_reader=lambda p:read(p,extra_reader),**kwargs)

    with patch.object(source,'supported_native',capture):
        _,selection = source.full_predicate_tables()
        previous = source.translated_mask_components(selection)
    assert len(stats) == 2
    for (n,digest,outputs),physical in zip(stats,previous[-1],strict=True):
        assert n == physical[0]
        assert digest == {68400:'c338afa592fdb380cdd9af914fef9e6494b1d36baa8f2b68177f8f3417e06758',
                          90000:'e331f081e38cd4a2575e047fcdfaa19fb053251ccdeed7669ed2f8fec2366bf3'}[n]
        assert outputs == ((0,(1,0,0,0,0,0)),)*3 and physical[1:] == ((0,0,380),380,0)
        print("Original numbered file",n,digest,"old scored controls",physical[1:],
              "punctured,entropy,ranked public losses and stages",outputs,flush=True)


if __name__ == '__main__':
    parameter_checks()
    original_chart()
    raw_comparisons()
