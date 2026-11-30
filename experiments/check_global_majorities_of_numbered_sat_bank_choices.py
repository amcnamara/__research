"""Literal witnesses for the true projections and a failing global selector majority."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from charged_quartet_cuts_on_expanding_sat_sources import transversal_triples
from connected_five_clause_folded_sat_fixture import numbered_rows
from gaussian_witnesses_on_signed_ordinary_triples import loss
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word
from retained_folded_cycles_with_incompatible_sat_banks import (
    guarded_triangle_banks, points, support, three_bank_trap,
)


def groups_from_literals(source, coords):
    """Name ordered bank pairs from their required differences, independently of the fitter."""
    templates = defaultdict(list)
    for j,star in enumerate(source.stars):
        banks = [[],[]]
        for p,a,b in source.rows[30*j:30*j+30]:
            u,g = coords[abs(a)]
            v,h = coords[abs(b)]
            banks[p<0].append((min(u,v),max(u,v),int(1 ^ (a<0) ^ (b<0) ^ g ^ h)))
        signature = tuple(tuple(sorted(bank)) for bank in banks)
        templates[signature].append(star.pivot)
    names = sorted(templates)
    return names, [templates[sig] for sig in names]


def integrate(banks):
    graph = defaultdict(list)
    for a,b,bit in banks:
        graph[a].append((b,bit))
        graph[b].append((a,bit))
    values = {}
    for root in sorted(graph):
        if root in values:
            continue
        values[root] = 0
        stack = [root]
        while stack:
            a = stack.pop()
            for b,bit in graph[a]:
                other = values[a]^bit
                if b in values:
                    if values[b] != other:
                        return None
                else:
                    values[b] = other
                    stack.append(b)
    return values


def check_global_projections(signatures):
    n = len(signatures)
    full = []
    for bits in product((0,1), repeat=n):
        if integrate(e for p,b in enumerate(bits) for e in signatures[p][b]) is not None:
            full.append(bits)
    pins = 0
    for arity in (1,2):
        for selected in combinations(range(n),arity):
            realized = {tuple(word[p] for p in selected) for word in full}
            for values in product((0,1),repeat=arity):
                local = integrate(e for p,b in zip(selected,values) for e in signatures[p][b])
                assert (local is not None) == (values in realized)
                pins += 1
    return len(full),pins


def literal_majorities():
    output = []
    for make in (guarded_triangle_banks,three_bank_trap):
        _,raw = make(2,copies=2)
        for decorated in (False,True):
            printed = [row for block in print_native(raw,decorated)[2] for row in block]
            Random(20653).shuffle(printed)
            source, native_flag = record_from_native(printed)
            quotient = next(full_block_quotients(source,(2,)))[1]
            coords = quotient.coordinates
            sigs, members = groups_from_literals(source,coords)
            count,tests = check_global_projections(sigs)
            if make == guarded_triangle_banks:
                assert count == 3**2 * 2**(len(sigs)-4)
                output.append((make.__name__,len(printed),count,tests))
                continue
            graph = nx.Graph()
            bank_ids = defaultdict(set)
            for p,sig in enumerate(sigs):
                for b,bank in enumerate(sig):
                    for a,c,_ in bank:
                        graph.add_edge(a,c)
                        bank_ids[a,c].add((p,b))
            triples = set()
            for block in nx.biconnected_components(graph):
                if len(block)==3:
                    choices = set().union(*(bank_ids[min(a,c),max(a,c)]
                                            for a,c in graph.subgraph(block).edges))
                    assert len(choices)==3 and all(b==0 for _,b in choices)
                    triples.add(tuple(sorted(p for p,_ in choices)))
            assert len(triples)==2 and len(set().union(*map(set,triples))) == 6
            assert count == 7**len(triples)*2**(len(sigs)-3*len(triples))
            axes = {abs(v) for row in source.rows for v in row[1:]}
            physical = {abs(v):abs(v) for row in printed for v in row}
            selectors, full_words = [], []
            for j in range(3):
                bits = tuple(int(any(t[j]==p for t in triples)) for p in range(len(sigs)))
                chart = integrate(e for p,b in enumerate(bits) for e in sigs[p][b])
                assert chart is not None
                pivot_word = {p:bits[i] for i,group in enumerate(members) for p in group}
                selectors.append(pivot_word)
                pair = []
                for flip in (0,1):
                    word = dict(pivot_word)
                    word.update({v:chart.get(coords[v][0],0)^coords[v][1]^flip for v in axes})
                    assert loss(source.rows,word) == 0
                    literal, cost = lift_literal_word(printed,source.rows,native_flag,physical,word,0)
                    assert cost==0 and set(literal)==set(physical) and loss(printed,literal)==0
                    pair.append(literal)
                full_words.append(pair)
            assert all(sum(s[p] for s in selectors)<=1 for p in selectors[0])
            active = [e for sig in sigs for e in sig[0]]
            assert integrate(active) is None
            majority_scores = []
            for flip in (0,1):
                words = [pair[flip] for pair in full_words]
                majority = {v:int(sum(w[v] for w in words)>=2) for v in physical}
                assert not any(majority[p] for p in selectors[0])
                raw_cost = loss(source.rows,majority)
                whole_cost = loss(printed,majority)
                raw_majority = {v:majority[v] for v in axes|selectors[0].keys()}
                _, best_private = lift_literal_word(printed,source.rows,decorated,physical,raw_majority,raw_cost)
                assert whole_cost >= best_private == raw_cost > 45*len(source.stars)/16
                majority_scores.append((raw_cost,whole_cost))
            output.append((make.__name__,len(printed),count,tests,len(words)*2,majority_scores))
    return output


def honest_old_majority():
    """Three genuine satisfying old words, their honest right tables and their actual pivots."""
    scopes = [tuple(v+1 for v in row) for row in transversal_triples()]
    moving = scopes[0]
    frozen = next(row for row in scopes if not set(row)&set(moving))
    old = [tuple(-v for v in moving),*scopes[1:]]
    assert len(set(scopes))==len(scopes) and all(sum(v in row for row in scopes)==5
                                                for v in {x for row in scopes for x in row})
    old_words = [{v:int(v!=zero) for row in scopes for v in row} for zero in moving]
    assert all(loss(old,w)==0 for w in old_words)
    domain = support((7,0))
    ys = points((7,0))
    first_zero = [sum(1<<z for z in ys if next(j for j in range(3) if not ((z//8)>>j)&1)==k)
                  for k in range(3)]
    masks = (0,domain^first_zero[0],first_zero[0]^first_zero[1])
    rng = Random(206541)
    records = []
    keys = set()
    copies = 2
    for j in range(3):
        slots = [(3*i+j,3*i+(j+1)%3) for i in range(15)]
        free = iter(sorted(set(range(60))-{v for pair in slots for v in pair}))
        frame = []
        for i in range(30):
            if i<15:
                a,b = masks[j],masks[(j+1)%3]
                indices = slots[i]
            else:
                a = rng.getrandbits(64)&domain
                optional = rng.choice([z for z in ys if (z//8)>>j&1])
                b = a^domain^(1<<optional)
                indices = next(free),next(free)
            assert a^b not in (0,domain)
            assert all(((a^b)>>z)&1 for z in ys if (1^((z//8)>>j&1))==int(i>=15))
            reverse = rng.randrange(2)
            for m,ix in zip((a,b),indices):
                key = min(m,m^domain),ix
                keys.add(key)
                frame.append((key,reverse^int(m!=key[0])))
        assert len({key[1] for key,_ in frame})==60
        records.append((frame,4 if j==1 else 1))
    codes = list(range(1,len(keys)+1))
    rng.shuffle(codes)
    names = {key:(v,rng.randrange(2)) for key,v in zip(sorted(keys),codes)}
    frames,roles = [],[]
    for j,(frame,mass) in enumerate(records):
        terms = tuple(-names[key][0] if bit^names[key][1] else names[key][0] for key,bit in frame)
        frames.extend(((terms,mass),(tuple(-x for x in terms),mass)))
        roles.extend([j]*(2*mass*copies))
    raw = numbered_rows(frames,copies)
    pivots = [abs(raw[30*i][0]) for i in range(len(roles))]
    outcomes = []
    for decorated in (False,True):
        printed = [row for block in print_native(raw,decorated)[2] for row in block]
        rng.shuffle(printed)
        source,flag = record_from_native(printed)
        physical = {abs(v):abs(v) for row in printed for v in row}
        pairs = []
        for w in old_words:
            point = 8*sum(w[v]<<j for j,v in enumerate(moving)) + sum(w[v]<<j for j,v in enumerate(frozen))
            assert point in ys
            bits = {v:((m>>point)&1)^gauge for (m,_),(v,gauge) in names.items()}
            selectors = {p:1^w[moving[j]] for p,j in zip(pivots,roles)}
            literal_pair = []
            for flip in (0,1):
                native_input = dict(selectors)|{v:bit^flip for v,bit in bits.items()}
                assert loss(source.rows,native_input)==0
                out,cost = lift_literal_word(printed,source.rows,flag,physical,native_input,0)
                assert set(out)==set(physical) and cost==loss(printed,out)==0
                literal_pair.append(out)
            pairs.append(literal_pair)
        scores = []
        for flip in (0,1):
            maj = {v:int(sum(pair[flip][v] for pair in pairs)>=2) for v in physical}
            assert all(maj[p]==0 for p in pivots)
            c = loss(source.rows,maj)
            scores.append((c,loss(printed,maj)))
            assert c==120 and c>45*len(pivots)/16
        outcomes.append((len(old),len(pivots),len(printed),scores))
    return outcomes


if __name__ == "__main__":
    print("Global extensions of all local one- and two-bank settings; three full fixed-pivot pairs",
          literal_majorities())
    print("Three all-input honest old words and their checked native majorities",honest_old_majority())
