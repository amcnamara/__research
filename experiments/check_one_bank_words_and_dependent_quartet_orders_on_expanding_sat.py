"""Price the two measured row orders and the constant-polarity certificates on actual inputs."""

from collections import Counter, defaultdict
from itertools import combinations

from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full, direct_counts
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from choosing_pivot_polarities_before_exterior_pairs import forest_word, parity_error
from connected_five_clause_folded_sat_fixture import numbered_rows
from css_regular_recognition import linear_solve
from ordered_connected_words_from_weighted_signed_cuts import verified_ordered_cut_pair
from rank_priced_quartet_fits_on_received_sat_packets import (
    fit_numbered_rows, fit_signed_rows, one_bank_native_words,
)
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from shared_right_masks_on_the_degree_five_sat_expander import shared_mask_inventory


def lifted_source(sheets):
    base = transversal_triples()
    rows = tuple(tuple(15*((s+1) % sheets if c == j == 0 else s)+v
                       for j, v in enumerate(row))
                 for s in range(sheets) for c, row in enumerate(base))
    colors = tuple((i+2*j) % 5 for i in range(5) for j in range(5)) * sheets
    return rows, colors


def old_links(old, colors, small):
    incident = defaultdict(list)
    for c, row in enumerate(old):
        for v in row:
            incident[v].append(c)
    assert all(sorted(colors[c] for c in group) == list(range(5)) for group in incident.values())
    graph = defaultdict(set)
    for group in incident.values():
        for a, b in combinations(group, 2):
            assert b not in graph[a]
            graph[a].add(b)
            graph[b].add(a)
    assert all(len(graph[c]) == 12 for c in range(len(old)))
    reached, frontier = set(), {0}
    while frontier:
        reached.update(frontier)
        frontier = set.union(*(graph[c] for c in frontier)) - reached
    assert len(reached) == len(old)
    groups = [incident[min(incident)]] if small else incident.values()
    return sorted(edge for group in groups for edge in combinations(group, 2))


def primary_optimum(rows, links, side):
    """Independently impose every forced or free primary pair parity and all trap constraints."""
    primary = rows[:120*len(links)]
    active = [(a,b) for p,a,b in rows if (p < 0) == side]
    forced = {tuple(sorted((abs(a),abs(b)))) for p,a,b in primary if (p < 0) == side}
    requirements = list(active)
    for _, a, b in primary:
        selected = tuple(sorted((abs(a),abs(b)))) in forced
        requirements.append((a if selected else -a, b))
    word = forest_word(requirements)
    assert parity_error(requirements, word) == 0
    missing = {abs(v) for row in rows for v in row[1:]} - word.keys()
    word.update(dict.fromkeys(missing, 0))
    assert parity_error([(a,b) for _,a,b in rows], word) > 0
    cyclic = full = 0
    for i in range(0,len(primary),30):
        parity = [word[abs(a)] ^ word[abs(b)] ^ (a<0) ^ (b<0)
                  for _,a,b in primary[i:i+30]]
        left, right = divmod((i//30)%225,15)
        cyclic += parity[left] == parity[15+right]
        ones, other = sum(parity[:15]), sum(parity[15:])
        full += ones*other + (15-ones)*(15-other)
    in_bank = {edge[side] for edge in links}
    unavoidable = sum(a in in_bank and b in in_bank for a,b in links)
    assert (cyclic,full) == (4*unavoidable,900*unavoidable)
    return word, unavoidable


def price_orders(rows, names, small, stats):
    cyclic = direct_counts(rows, False)
    full = direct_counts(rows, True)
    assert len(cyclic) == len(rows)//30
    assert len(full) == (2503 if small else 34003)
    if small:
        at = {v:1<<i for i,v in enumerate(names)}
        equations = [(sum(at[v] for v in s),next(iter(w))) for s,w in cyclic.items()]
        assert all(w.total() == 1 for w in cyclic.values())
        assert linear_solve(equations) is None
        removable = [j for j in range(len(equations))
                     if linear_solve(equations[:j]+equations[j+1:]) is not None]
        assert removable == [1]
        stats["single-row deletions"] += len(equations)
    for counts, pair, cap in ((cyclic,(3,2) if small else (114,82),2 if small else 9),
                              (full,(73,73) if small else (328,356),9)):
        for control, width in zip((True,False),pair,strict=True):
            order = tuple(counts) if control else None
            fit = fit_signed_rows(counts,names,cap,supplied=order)
            assert max(fit.widths) == width and fit.floor == (4 if counts is full else 0)
            stats["measured cut ranks"] += len(fit.widths)
            if width > cap:
                assert fit.method == "over rank cap" and fit.word is None
                stats["over-cap orders"] += 1
            else:
                assert fit.method == "weighted interface" and (fit.optimum,fit.states)==(1,57)
                assert fit_signed_rows(counts,names,cap-1,supplied=order).word is None


def printed_controls(rows, small, stats):
    pivots = {abs(p) for p,_,_ in rows}
    names = sorted({abs(v) for _,a,b in rows for v in (a,b)})
    price_orders(rows,names,small,stats)
    for decorated in (False,True):
        printed = print_permuted(rows,decorated,2607)
        cut = verified_ordered_cut_pair(printed)
        wrong, score = (3660,66) if small else (54060,492)
        assert (cut.method,cut.block_length,cut.measured_errors,cut.charged_deletion)==(
            "full signed banks",2,wrong,225*len(pivots))
        assert cut.costs == (score,score)
        check_full(printed,rows,cut.words,cut.costs,stats)
        del cut
        identity = {abs(v):abs(v) for clause in printed for v in clause}
        # Choose the cheaper pivot on the blind zero exterior without using the output reader.
        raw = dict.fromkeys(names,0)
        for i in range(0,len(rows),30):
            arms = Counter(p<0 for p,a,b in rows[i:i+30] if a>0 and b>0)
            raw[abs(rows[i][0])] = int(arms[False]>arms[True])
        default = 152 if small else 1760
        zero,_ = lift_literal_word(printed,rows,decorated,identity,raw,default)
        check_full(printed,rows,(zero,),(default,),stats)
        assert default*32 >= 3*len(rows) > score*32
        del identity, zero
        if small:
            for control, cap, states in ((True,3,157),(False,2,57)):
                fit = fit_numbered_rows(printed, supplied_order=control, rank_cap=cap)
                assert (fit.fit.states,fit.fit.optimum,fit.costs)==(states,1,(124,124))
                assert 124*32 < 3*len(rows)
                check_full(printed,rows,fit.words,fit.costs,stats)
            del fit
        for side in (False, True):
            words = one_bank_native_words(printed,negative=side)
            assert len(words)==2
            assert all(words[0][p] == words[1][p] == int(side) for p in pivots)
            assert all(words[0][v] ^ words[1][v] for v in names)
            check_full(printed,rows,words,(0,0),stats)
            del words


def main():
    stats = Counter()
    for sheets, small in ((1,True),(1,False),(2,False),(3,False),(5,False)):
        old, colors = lifted_source(sheets)
        links = old_links(old,colors,small)
        inventory, _, count = shared_mask_inventory(91843,one_clique=small,rows=old,colors=colors)
        rows = numbered_rows(inventory,2)
        assert count==len(links) and len(rows)==120*(len(links)+2)
        for side in (False,True):
            word, forced = primary_optimum(rows,links,side)
            assert forced == (6 if small else 138*sheets)
            for flip in (0,1):
                raw = {v:bit^flip for v,bit in word.items()} | {abs(p):int(side) for p,_,_ in rows}
                assert all(any(raw[abs(v)] != (v<0) for v in row) for row in rows)
                stats["constructed original rows"] += len(rows)
        pairs = [(a,b) for _,a,b in rows]
        assert parity_error(pairs,forest_word(pairs)) > 0
        if sheets == 1:
            printed_controls(rows,small,stats)
        elif sheets == 2:
            for decorated in (False,True):
                printed = print_permuted(rows,decorated,2610)
                words = one_bank_native_words(printed,negative=decorated)
                assert len(words)==2
                check_full(printed,rows,words,(0,0),stats)
                del printed, words
        stats["connected input controls"] += 1
        print("shared signed source",sheets,len(links),len(rows)//30,forced,flush=True)
    # Give the second copy of each source frame reversed pivot signs. Both
    # global selectors now include every edge of the explicitly inconsistent union.
    inventory,_,_ = shared_mask_inventory(91843,one_clique=True)
    rows = numbered_rows(inventory,2)
    switched = [(-p if (i//30)%2 else p,a,b) for i,(p,a,b) in enumerate(rows)]
    old, colors = lifted_source(1)
    exterior, _ = primary_optimum(rows,old_links(old,colors,True),False)
    pivots = {abs(row[0]):(i//30)%2 for i,row in enumerate(rows)}
    for decorated in (False,True):
        printed = print_permuted(switched,decorated,2611)
        for side in (False,True):
            assert one_bank_native_words(printed,negative=side) == ()
            stats["inconsistent polarity controls"] += 1
        identity = {abs(v):abs(v) for clause in printed for v in clause}
        for flip in (0,1):
            raw = pivots | {v:b^flip for v,b in exterior.items()}
            fixed, _ = lift_literal_word(printed,switched,decorated,identity,raw,0)
            check_full(printed,switched,(fixed,),(0,),stats)
    print(dict(stats),flush=True)


if __name__ == "__main__":
    main()
