"""Replay hidden-length word selection, unequal clone partitions and the numbered fallback."""

from collections import Counter
from random import Random

from check_eliminating_signed_quartets_on_a_numbered_sat_quotient import score_every_clause
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows, path_inventory
from eliminating_signed_quartets_on_a_numbered_sat_quotient import opposite_positive_pairs
from exact_exterior_sign_balance_on_the_complete_pivot_reduction import balanced_fallback
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from new_old_signs_on_the_connected_full_block_sat_selector import changed_old_source, chart_inventory
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_source
from regular_socket_lifts_of_balanced_pivot_rows import SocketLift
from selecting_a_native_sat_word_from_ordered_replication_hypotheses import (
    VerifiedWord, checked_candidates, first_passing_word,
)


def print_permuted(rows,decorated,seed):
    _,_,blocks = print_native(rows,decorated)
    rng = Random(seed)
    printed = []
    for block in blocks:
        for row in block:
            row = list(row)
            rng.shuffle(row)
            printed.append(tuple(row))
    rng.shuffle(printed)
    return printed


def check_candidate(printed,raw,candidate,stats):
    assert score_every_clause(printed,candidate.assignment) == candidate.failures
    raw_loss = sum(not any(candidate.assignment[abs(v)] == int(v>0) for v in clause)
                   for clause in raw)
    assert raw_loss == candidate.failures
    assert candidate.passes == (32*raw_loss < 3*len(raw))
    stats["verified complete candidates"] += 1
    stats["raw row comparisons"] += len(raw)
    stats["numbered clause comparisons"] += len(printed)


def small_lists():
    stats = Counter()
    for heavy,seed in ((3,7411),(1,8041)):
        inv = path_inventory(2,heavy,seed=seed)
        raw = numbered_rows(inv,4)
        for decorated in (False,True):
            printed = print_permuted(raw,decorated,2607)
            reports = []
            for candidate in checked_candidates(printed):
                check_candidate(printed,raw,candidate,stats)
                reports.append((candidate.length,candidate.method,candidate.failures,candidate.passes))
            if heavy == 3:
                assert reports == [(k,"measured cut",52,True) for k in (1,2,4) for _ in (0,1)]
            else:
                assert reports == [(k,method,cost,passes) for k in (1,2,4)
                                   for method,cost,passes in (("measured cut",92,False),
                                                            ("minimum degree",108,False),
                                                            ("opposite positive pairs",0,True))
                                   for _ in (0,1)]
            best = first_passing_word(printed)
            assert (best.length,best.method,best.failures,True) == next(r for r in reports if r[3])
            check_candidate(printed,raw,best,stats)
    return stats


def multicopy():
    stats = Counter()
    inventory = path_inventory(2,3,seed=7411,opposed=True)
    base = tuple(frame for frame,multiplicity in inventory for _ in range(multiplicity))
    lift = SocketLift(base,32,64,Random(2607),by_sign=True)
    raw = ordinary_rows(tuple(lift.materialize()))
    source = record_source(raw)
    p = len(source.stars)
    lengths = [v for v in range(1,p+1) if p % v == 0]
    class_counts = {}
    for length,q in full_block_quotients(source,lengths):
        observed = [{q.coordinates[v] for v in cloud} for cloud in lift.clouds.values()]
        class_counts[length] = len({label for cloud in observed for label,_ in cloud})
        if length != 1:
            assert all(len(group) == 1 for group in observed)
            assert len({next(iter(group))[0] for group in observed}) == len(observed)
            stats["true clone classes checked"] += len(observed)
    assert p == 384 and class_counts == {1:360,4:135,8:135,16:135,32:135}
    for decorated in (False,True):
        printed = print_permuted(raw,decorated,22070)
        for length,target_count in ((1,4),(4,2),(32,2)):
            reports = []
            for candidate in checked_candidates(printed,state_power=2,lengths=(length,)):
                check_candidate(printed,raw,candidate,stats)
                reports.append((candidate.method,candidate.marks,candidate.failures,candidate.passes))
            assert len(reports) == target_count
            if length == 1:
                assert reports == [("measured cut",93,1211,False),("measured cut",93,1208,False),
                                   ("opposite positive pairs",4,0,True),
                                   ("opposite positive pairs",4,0,True)]
            else:
                assert reports == [("measured cut",13,32,True)]*2
        assert first_passing_word(printed,lengths=(2,)) is None
        selected = first_passing_word(printed,state_power=2)
        assert (selected.length,selected.method,selected.failures) == (1,"opposite positive pairs",0)
        check_candidate(printed,raw,selected,stats)
        true_trial = first_passing_word(printed,state_power=2,lengths=(2,32))
        assert (true_trial.length,true_trial.method,true_trial.failures) == (32,"measured cut",32)
        check_candidate(printed,raw,true_trial,stats)
    print("multicopy finite input",p,class_counts,"native cutoff",3*len(raw)//32,flush=True)
    return stats


def fallback_and_boundary():
    stats = Counter()
    for degree in (4,12,60):
        raw = tuple(balanced_fallback(degree))
        for decorated in (False,True):
            printed = print_permuted(raw,decorated,300+degree)
            candidate = first_passing_word(printed)
            assert (candidate.length,candidate.method,candidate.failures) == (None,"zero",0)
            check_candidate(printed,raw,candidate,stats)
    for s in range(32,257,32):
        boundary = 3*s//32
        for loss in (boundary-1,boundary,boundary+1):
            assert VerifiedWord(None,"test",0,None,loss,s,{}).passes == (loss < boundary)
            stats["strict comparison tests"] += 1
    return stats


def frustrated_residual():
    """The positive banks admit two zero-loss orientations despite an odd residual triangle."""
    inventory = []
    negative_pairs = [(1,2),(2,3),(3,-1),(1,2)]
    for j,pair in enumerate(negative_pairs):
        fresh = 4+60*j
        frame = list(range(fresh,fresh+60))
        frame[30+2*j:32+2*j] = pair
        inventory.append((tuple(frame),1))
    raw = numbered_rows(inventory,1)
    counts = marked_counts(inventory,1)
    sites = sorted({abs(v) for frame,_ in inventory for v in frame})
    equations = [(abs(a),abs(b),1^(a<0)^(b<0)) for p,a,b in raw if p>0]
    assert opposite_positive_pairs(sites,equations,counts) is None
    word,marked = opposite_positive_pairs(sites,equations,counts,require_floor=False)
    assert marked == 1
    stats = Counter()
    for decorated in (False,True):
        printed = print_permuted(raw,decorated,70019)
        for flip in (0,1):
            exterior = {v:b^flip for v,b in word.items()}
            assignment = lift_named_word(raw,optimal_word(raw,exterior),decorated)
            candidate = VerifiedWord(1,"opposite positive pairs",flip,marked,0,len(raw),assignment)
            check_candidate(printed,raw,candidate,stats)
    return stats


def numbered_pivot_roster():
    """Consume the checked-roster inverse on the changed old signs and matched-size packet."""
    stats = Counter()
    for cores,expected in ((2,135),(3,471)):
        inventory,_ = chart_inventory(changed_old_source(cores),13217,fixed_size=True)
        rows = numbered_rows(inventory,3)
        for decorated in (False,True):
            printed = print_permuted(rows,decorated,2607)
            selected = first_passing_word(printed)
            assert selected is not None
            assert (selected.length,selected.method,selected.failures) == (1,"measured cut",expected)
            check_candidate(printed,rows,selected,stats)
            assert selected.passes
    return stats


if __name__ == "__main__":
    for check in (small_lists,multicopy,fallback_and_boundary,frustrated_residual,numbered_pivot_roster):
        print(check.__name__,dict(check()),flush=True)
