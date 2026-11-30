"""Independent row costs, interface profiles, and native lifts on the supplied expanding fixtures."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from check_charged_quartet_cuts_on_expanding_sat_sources import channel_frames, reconstructed_old_word
from check_eliminating_signed_quartets_on_a_numbered_sat_quotient import score_every_clause
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from connected_five_clause_folded_sat_fixture import numbered_rows
from eliminating_signed_quartets_on_a_numbered_sat_quotient import certify_quartet_minimum
from fractional_pieces_on_contaminated_numbered_sat_quotients import fit_fractional_quartets
from gaussian_witnesses_on_signed_ordinary_triples import lift_named_word
from high_girth_tables_for_balanced_pivot_sources import optimal_word, ordinary_rows
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from rank_priced_quartet_fits_on_received_sat_packets import circuit_order, fit_numbered_rows, fit_signed_rows


def rank(rows):
    rows = list(rows)
    dimension = 0
    for bit in range(max(rows,default=0).bit_length()):
        pivot = next((j for j in range(dimension,len(rows)) if rows[j]>>bit&1),None)
        if pivot is None:
            continue
        rows[dimension],rows[pivot] = rows[pivot],rows[dimension]
        for j in range(dimension+1,len(rows)):
            if rows[j]>>bit&1:
                rows[j] ^= rows[dimension]
        dimension += 1
    return dimension


def finite_costs():
    rng = Random(5649)
    stats = Counter()
    for n in range(4,10):
        sites = list(range(n))
        options = list(combinations(sites,4))
        for j in range(12):
            scopes = rng.sample(options,min(len(options),n+5))
            counts = {s:Counter({0:rng.randrange(6),1:rng.randrange(6)}) for s in scopes}
            if j%3 == 0:
                counts[scopes[0]][j%2] += 1<<68
            masks = {s:sum(1<<v for v in s) for s,w in counts.items() if w[0]!=w[1]}
            optimum = min(sum(w[1^((sum((x>>i)&1 for i in s))%2)] for s,w in counts.items())
                          for x in range(1<<n))
            stats["literal truth assignments"] += 1<<n
            for supplied in (None,scopes):
                ordered = circuit_order(masks) if supplied is None else [s for s in supplied if s in masks]
                rm = [masks[s] for s in ordered]
                widths = tuple(rank(rm[:i])+rank(rm[i:])-rank(rm) for i in range(len(rm)+1))
                fit = fit_signed_rows(counts,sites,n,supplied=supplied)
                assert fit.widths == widths and fit.optimum == optimum
                recorded = sum(w[1^(sum(fit.word[v] for v in s)%2)] for s,w in counts.items())
                assert recorded == optimum
                stats["independent rank cuts"] += len(widths)
                stats["weighted exact optima"] += 1
                if fit.method == "weighted interface" and max(widths)>0:
                    capped = fit_signed_rows(counts,sites,max(widths)-1,supplied=supplied)
                    assert capped.word is None and capped.states == 0 and capped.widths==widths
                    stats["strict rank cutoffs"] += 1
    return stats


def direct_counts(rows,all_pairs):
    result = defaultdict(Counter)
    for j in range(len(rows)//30):
        block = rows[30*j:30*j+30]
        positives = [row[1:] for row in block if row[0]>0]
        negatives = [row[1:] for row in block if row[0]<0]
        for t in (range(225) if all_pairs else (j%225,)):
            p,n = divmod(t,15)
            literals = positives[p]+negatives[n]
            result[tuple(sorted(map(abs,literals)))][1^((sum(a<0 for a in literals))%2)] += 1
    return result


def check_full(printed,raw,words,costs,stats):
    for word,cost in zip(words,costs,strict=True):
        assert score_every_clause(printed,word)==cost
        assert sum(not any(word[abs(v)] == int(v>0) for v in clause) for clause in raw)==cost
        stats["full numbered words"] += 1
        stats["literal original clauses"] += len(raw)
        stats["literal native clauses"] += len(printed)


def nonlocal_failures():
    old = exchanged_source(1,64,old_gauge=301)
    stats = Counter()
    for subset,p,cut_cost,exact_cost,crossing,wrong,full_rank in (
            ((0,1,4,5),144,428,316,65,5,(74,132)),
            (None,336,952,792,108,9,(134,290))):
        inventory = exchange_inventory(old,subset=subset,heavy=1,seed=9053)
        rows = numbered_rows(inventory,4)
        names = sorted({abs(v) for _,a,b in rows for v in (a,b)})
        cyclic,full = (direct_counts(rows,all_pairs) for all_pairs in (False,True))
        assert sum(w.total() for w in cyclic.values())==p
        cut,_,_ = fit_fractional_quartets(cyclic,3*(p.bit_length()-1))
        assert (cut.cut_weight,cut.measured_loss)==(crossing,wrong)
        assert all(w.total()==1 for w in cyclic.values())
        assert 32*cut_cost >= 3*len(rows) > 32*exact_cost
        fp = certify_quartet_minimum(full,names)
        assert fp.floor == 8 and fp.lower == fp.loss == 120
        for decorated in (False,True):
            printed = print_permuted(rows,decorated,2607)
            cut_words = [lift_named_word(rows,optimal_word(rows,{v:cut.word.get(v,0)^q for v in names}),
                                         decorated) for q in (0,1)]
            check_full(printed,rows,cut_words,(cut_cost,cut_cost),stats)
            for control in (True,False):
                fit = fit_numbered_rows(printed,supplied_order=control,rank_cap=0)
                assert max(fit.fit.widths)==0 and fit.fit.optimum==0
                assert fit.costs==(exact_cost,exact_cost)
                check_full(printed,rows,fit.words,fit.costs,stats)
            closed = verified_ordered_cut_pair(printed)
            assert (closed.method,closed.measured_errors,closed.costs)==("full signed banks",120,(0,0))
            check_full(printed,rows,closed.words,closed.costs,stats)
        observed = []
        for control in (True,False):
            fit = fit_signed_rows(full,names,8,supplied=tuple(full) if control else None)
            assert fit.method=="over rank cap"
            observed.append(max(fit.widths))
        assert tuple(observed)==full_rank
        print("genuine nonlocal cut",p,cut_cost,exact_cost,full_rank,flush=True)
    return stats


def switched_transversal():
    old = transversal_triples()
    flips = {0,6,12,18}
    planted,*_ = reconstructed_old_word(old,flips)
    frames,producer,parts,*_ = channel_frames(old,planted,4,24,1044,flips)
    rows = ordinary_rows(tuple((j,f) for j,f in enumerate(frames) for _ in range(2)))
    # The independently supplied domains partition the estimator. The receiver
    # below gets just the shuffled ternary clauses of its chosen native printer.
    owner = {v:i for i,part in enumerate(parts) for v in part}
    full = direct_counts(rows,True)
    crossing = sum(w.total() for s,w in full.items() if len({owner[v] for v in s})>1)
    assert (len(rows),crossing,sum(w.total() for w in full.values()))==(2880,21556,21600)
    stats = Counter()
    for decorated in (False,True):
        printed = print_permuted(rows,decorated,8756)
        for full_bank in (False,True):
            for control,w in ((True,15),(False,27)):
                fit = fit_numbered_rows(printed,all_pairs=full_bank,supplied_order=control,rank_cap=0)
                assert fit.fit.method=="consistent" and fit.fit.optimum==0
                assert max(fit.fit.widths)==(w if full_bank else 0)
                assert fit.costs==((0,0) if full_bank else (306,306))
                check_full(printed,rows,fit.words,fit.costs,stats)
        exterior = {v:0 for v in producer}
        compare = [(exterior,292),(producer,52)]
        for word,cost in compare:
            full_word = lift_named_word(rows,optimal_word(rows,word),decorated)
            check_full(printed,rows,[full_word],[cost],stats)
    return stats


if __name__ == "__main__":
    for check in (finite_costs,nonlocal_failures,switched_transversal):
        print(check.__name__,dict(check()),flush=True)
