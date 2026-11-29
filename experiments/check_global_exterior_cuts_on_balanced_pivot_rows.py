"""Certify signed exterior optima and score the planted and completed native clauses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, cos, log, log2, pi, sqrt
from random import Random

import networkx as nx

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from choosing_pivot_polarities_before_exterior_pairs import named_two_sat, odd_literal_word
from exterior_pair_waves_before_pivot_repair import role_rows
from global_exterior_cuts_on_balanced_pivot_rows import (
    GroupedCycleLift, certified_cut, global_printed_word, global_word, repair_incidence_lift, score_cut,
)
from joint_pivot_bias_and_exterior_gram import block_gram, opposition
from signed_charge_moments_on_euler_pivot_rows import reduce_mask, xor_basis


def low_order_oracle():
    certified = rejected = candidates = 0
    for n in range(3,6):
        pairs = list(combinations(range(n),2))
        for signs in product((-1,1), repeat=len(pairs)):
            weights = dict(zip(pairs,signs))
            exact = max(sum(w*(1-2*(bits[i]^bits[j])) for (i,j),w in weights.items())
                        for bits in product(range(2), repeat=n))
            result = certified_cut(list(range(n)),weights)
            if result is None:
                rejected += 1
            else:
                x,_,root = result
                assert sum(w*(1-2*(x[i]^x[j])) for (i,j),w in weights.items()) == exact
                assert root is None or n*root == 2*exact
                certified += 1
            candidates += 2**n
    assert certified and rejected
    return certified, rejected, candidates


def clique_fixture(rng):
    rows = []
    gauges = {v:rng.randrange(2) for v in range(62,123)}
    for p in range(1,62):
        z = rng.randrange(2)
        piv = rng.sample([0]*15+[1]*15,30)
        for j in range(1,31):
            a,b = 62+(p-1+j)%61, 62+(p-1-j)%61
            wrong = j <= 6
            left = int(piv[j-1] == z) if wrong else rng.randrange(2)
            sa,sb = left^gauges[a], left^(not wrong)^gauges[b]
            rows.append(((-p if piv[j-1] else p),(-a if sa else a),(-b if sb else b)))
    result = global_word(rows,range(1,62))
    assert result.method == "flat leading eigenvector" and result.eigenvalue == 36
    assert result.wrong == 366 and min(result.costs) == literal_score(rows,result.word) == 0
    assert len({result.word[k]^v for k,v in gauges.items()}) == 1
    groups = role_rows(rows,range(1,62))
    assert len({axis for axis,_ in block_gram(groups).axes.values()}) == 61
    incidence = nx.Graph()
    incidence.add_edges_from((abs(a),abs(b)) for _,a,b in rows)
    assert nx.is_biconnected(incidence) and incidence.number_of_edges() == len(rows)
    assert named_two_sat(set(gauges),[(a,b) for _,a,b in rows]) is None
    assert odd_literal_word(rows) is None
    printed = 0
    for mode in (False,True):
        original = [row for packet in print_native(rows,mode)[2] for row in packet]
        shuffled,rename = transformed(original,rng)
        actual, decoded = global_printed_word(shuffled,{abs(rename[p]) for p in range(1,62)})
        assert min(decoded.costs) == literal_score(shuffled,actual) == 0 and decoded.wrong == 366
        printed += len(shuffled)
    return len(rows), result.wrong, result.eigenvalue, printed


def printed_controls(rng):
    family = GroupedCycleLift(1,1)
    fixed = list(range(1,family.pivots+1))
    controls = []
    total = priced = 0
    for kind,edits in (("positive",()),("failing",()),("failing",[(1,0)]),
                       ("reoriented",[(1,0)])):
        rows,plant = family.signing(kind, Random(94641), edits)
        result = global_word(rows,fixed)
        assert not literal_score(rows,plant)
        evens = sum(sum(plant[abs(v)]^(v<0) for v in row)%2 == 0 for row in rows)
        if kind != "positive":
            assert evens == 2*len(edits)
            assert (odd_literal_word(rows) is None) == bool(edits)
            assert result.wrong == 420
            assert min(result.costs) == (90 if kind == "failing" else 0)
        else:
            assert result.wrong == 180 and min(result.costs) == 0
        for mode in (False,True):
            original = [r for block in print_native(rows,mode)[2] for r in block]
            received,gauge = transformed(original,rng)
            word, answer = global_printed_word(received,{abs(gauge[p]) for p in fixed})
            assert literal_score(received,word) == min(result.costs) == min(answer.costs)
            assert answer.wrong == result.wrong
            total += len(received)
        for _ in range(40):
            chosen = {k:rng.randrange(2) for k in plant if k not in fixed}
            word, prices = score_cut(rows,chosen)
            wrong = sum(chosen[abs(a)]^chosen[abs(b)]^opposition(a,b) for _,a,b in rows)
            assert 4*min(prices) <= wrong and literal_score(rows,word) == min(prices)
            priced += len(rows)
        controls.append((kind,len(edits),evens,result.wrong,result.costs))
    return controls,total,priced


def noise_columns():
    lift = GroupedCycleLift(1,1)
    clean,_ = lift.signing("failing",Random(91))
    columns = defaultdict(int)
    for i,row in enumerate(clean):
        for v in row:
            columns[abs(v)] |= 1 << i
    basis,_ = xor_basis(columns.values())
    singles = {reduce_mask(1<<i,basis)[0] for i in range(len(clean))}
    projected = []
    for p in range(1,lift.pivots+1):
        for j in range(8):
            noisy,plant = lift.signing("failing",Random(91),[(p,j)])
            delta = sum(1<<k for k,(first,second) in enumerate(zip(clean,noisy)) if first!=second)
            assert delta.bit_count() == 2 and not literal_score(noisy,plant)
            projected.append(reduce_mask(delta,basis)[0])
    rank = len(xor_basis(projected)[0])
    assert rank >= 7*lift.pivots-60 and all(a and a not in singles for a in projected)
    return len(projected),rank,len(singles),len(clean)*len(projected)


def lifted_controls(rng):
    perms = list(permutations(range(3)))
    products_seen = Counter()
    for a,b,c,d in product(perms,repeat=4):
        products_seen[tuple(b[a.index(i)] for i in range(3)),
                      tuple(d[c.index(i)] for i in range(3))] += 1
    assert len(products_seen) == 36 and set(products_seen.values()) == {36}
    lift = GroupedCycleLift(1,7,rng)
    def counts():
        edges = [Counter(),Counter()]
        for star in range(lift.stars):
            for fiber in range(lift.sheets):
                for r in range(30):
                    pair = tuple(sorted(lift.edge(star,fiber,r)))
                    edges[0][pair] += 1
                    edges[1][pair] += 1-2*((r-star)%15 < 7)
        return edges
    initial = counts()
    touched = set()
    switches = 0
    for _ in range(260):
        star,r = rng.randrange(lift.stars),rng.randrange(30)
        sheet,donor = rng.sample(range(lift.sheets),2)
        endpoints = set(lift.edge(star,sheet,r)+lift.edge(star,donor,r))
        if endpoints & touched:
            continue
        touched.update(endpoints)
        slot = (2*r+star//15+rng.randrange(2))%60
        lift.switch(star,slot,sheet,donor)
        switches += 1
    for signed,(before,after) in enumerate(zip(initial,counts())):
        change = Counter()
        for pair in before.keys()|after.keys():
            for v in pair:
                change[v] += abs(before[pair]-after[pair])
        assert max(change.values()) == 2
        for values in (before,after):
            quotient = defaultdict(Counter)
            for (u,v),w in values.items():
                quotient[u][(v-lift.pivots-1)//lift.sheets] += w
                quotient[v][(u-lift.pivots-1)//lift.sheets] += w
            assert all(len(q) == 2 and len(set(q.values()))==1 for q in quotient.values())
            assert {next(iter(q.values())) for q in quotient.values()} == ({1} if signed else {15})
    return sum(products_seen.values()), len(products_seen), switches, len(touched)


def repair_controls():
    size = 85
    graph, types, mates = nx.Graph(),{},{}
    for base,sheet in product(range(2),range(size)):
        p = 1+base*size+sheet
        neighbors = []
        for slot in range(2):
            idx = sheet
            if base == slot == 1 and sheet >= 3:
                idx = 3+(sheet-3+1)%(size-3)
            v = 1+(2+slot)*size+idx
            graph.add_edge(p,v)
            types[p,v] = (base,slot)
            neighbors.append(v)
        for slot in range(2):
            mates[p,(base,slot)] = neighbors[1-slot]
    assert nx.girth(graph) == 4
    repaired, edits = repair_incidence_lift(graph,types,mates,8)
    assert len(edits)==3 and nx.girth(repaired)>8
    assert dict(graph.degree()) == dict(repaired.degree())
    assert len({v for edit in edits for v in edit}) == 6*len(edits)
    assert nx.is_connected(repaired) and nx.girth(graph)==4
    return len(graph), len(edits), int(nx.girth(repaired))


def two_sheet_spectrum(rng):
    repeats = 160
    old = [[0]*60 for _ in range(3)]
    new = [[0]*60 for _ in range(3)]
    draws = 0
    for shift,clone,r in product(range(2),range(15*repeats),range(30)):
        site = 2*r+shift
        phase = 1-2*(rng.randrange(2)^rng.randrange(2))
        for j,negatives in enumerate((0,3,7)):
            weight = 1-2*((r-clone)%15 < negatives)
            old[j][site] += weight
            new[j][site] += weight*phase
        draws += 2
    radii = [max(abs(w[i-1])+abs(w[i]) for i in range(60)) for w in new]
    for old_weights,radius,negatives in zip(old,radii,(0,3,7)):
        assert set(old_weights) == {(15-2*negatives)*repeats}
        assert radius < 2*min(old_weights)
    return draws, radii, [2*w[0] for w in old]


def constants():
    d=30_000_000
    assert 2*sqrt(d-1)+3 < (d/15)*cos(pi/30)
    assert d*(1-cos(pi/30)) > 2
    mu=common_price(15,F(1,4))
    assert d*float(mu-F(3,32))**2 > log(2)
    entropy = lambda p: -p*log2(p)-(1-p)*log2(1-p)
    assert entropy(.25)+(2/d+1/30)<log2(comb(30,15))/30
    assert 2*log(2)/d < 1/6000
    assert F(3,30)-F(3,32) == F(1,160)
    slack = 2*(1-cos(pi/30))/15*(319/102400)
    return d, float(mu), slack


def main():
    rng=Random(202611291018)
    print("Exhaustive small cut certificates, abstentions and word comparisons", low_order_oracle(),flush=True)
    print("Simple frustrated clique, optimum, certified eigenvalue and received rows",clique_fixture(rng),flush=True)
    print("Pivot edits, even counts, optimal raw costs, physical rows and arbitrary cut prices",printed_controls(rng),flush=True)
    print("Independent paired noises, syndrome rank, singleton syndromes and planted scores",noise_columns(),flush=True)
    print("Four slot permutations, independent edge pairs, disjoint switches and sites",lifted_controls(rng),flush=True)
    print("Separated cycle surgery on a cover",repair_controls(),flush=True)
    print("Literal slot coins, new spectral bounds and three exact top eigenvalues",two_sheet_spectrum(rng),flush=True)
    print("High-degree cutoff, fair price and near-optimal loss margin",constants(),flush=True)


if __name__ == "__main__":
    main()
