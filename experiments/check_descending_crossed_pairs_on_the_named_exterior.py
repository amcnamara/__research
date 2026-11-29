"""Test crossed-pair acquisition, conditional prices, and true high-reuse grid words."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from descending_crossed_pairs_on_the_named_exterior import (
    FOUR_SITE, MAX_WRONG, CrossedPairLaw, choose_pair_phases, complete_biclique_labels,
    crossed_pair_word, physical_crossed_pair_word,
)
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from packing_extreme_pivot_profiles import H0
from small_components_of_the_balanced_exterior import ExteriorComponents


def corner_prices():
    weights = [comb(14,i)*3**(14-i) for i in range(15)]
    tie = Q(sum(x*x for x in weights),4**28)
    assert FOUR_SITE==tie/480 and Q(28716,100000)<MAX_WRONG<Q(28717,100000)
    total = 0
    for a,b in product(range(4),repeat=2):
        for phase in range(4):
            equal = int(a==b^phase)
            changes = []
            for i,j in product(range(15),repeat=2):
                at = sum(min(i+(seed==a),j+(seed^phase==b)) for seed in range(4))*4
                independent = sum(min(i+(x==a),j+(y==b)) for x,y in product(range(4),repeat=2))
                assert at-independent==(4*equal-1)*int(i==j)
                changes.append((at-independent)*weights[i]*weights[j])
                total += 1
            assert Q(sum(changes),30*16*4**28)==FOUR_SITE*(4*equal-1)
            switches = int(a==b^phase)+int(a==b^phase^3)
            assert switches==int((a^b^phase).bit_count()%2==0)
    assert H0-FOUR_SITE/2<Q(3,32) and H0+3*FOUR_SITE>Q(3,32)
    degree = 3571320
    assert H0*(1-Q(30*195,degree))>Q(3,32)>H0*(1-Q(30*196,degree))
    return total,MAX_WRONG,H0-FOUR_SITE/2


def anchors():
    checks = 0
    for l,r in ((2,2),(2,3),(3,3)):
        graph = nx.complete_bipartite_graph(l,r)
        edges = [tuple(sorted(e)) for e in graph.edges]
        feasible = [tuple((x>>u^x>>v)&1 for u,v in edges) for x in range(1<<(l+r-1))]
        for charge in product(range(2),repeat=l*r):
            target = dict(zip(edges,charge))
            true = Q(min(sum(a!=b for a,b in zip(word,charge)) for word in feasible),l*r)
            label = complete_biclique_labels(graph,target)
            found = Q(sum((label[u]^label[v])!=target[u,v] for u,v in edges),l*r)
            assert true<=found<=2*true*(1-true)
            checks += 1
    return checks


def rectangular_rows(side,seed):
    """Thirty full layers; every opposite pair has a true one-quarter comparison error."""
    assert side%2==0 and side!=30
    rng = Random(seed)
    parents = side**2
    left = [[parents+2*t*side+i+1 for i in range(side)] for t in range(30)]
    right = [[parents+(2*t+1)*side+j+1 for j in range(side)] for t in range(30)]
    plant = {i:rng.randrange(2) for i in range(1,parents+60*side+1)}
    marks = {}
    rows = []
    for i,j in product(range(side),repeat=2):
        p = side*i+j+1
        quadrant = int(i<side//2 and j<side//2)
        chosen = []
        for t in range(30):
            b = int(t>=15)
            requested = plant[p]^(quadrant if b else 0)
            parity = 1^b^requested
            first = rng.randrange(2)
            if not parity and plant[p]==b:
                first = 1
            sites = left[t][i],right[t][j]
            signed = tuple(-v if plant[v]^bit else v for v,bit in zip(sites,(first,first^parity)))
            rows.append((-p if b else p,*signed))
            if t in (0,15):
                chosen.append(tuple(sorted(sites)))
        marks[p] = tuple(chosen)
    assert literal_score(rows,plant)==0
    return rows,plant,marks


def geometry(rows):
    pivots = defaultdict(list)
    scopes = set()
    for p,a,b in rows:
        pivots[abs(p)].append((p,a,b))
        triples = [tuple(sorted(e)) for e in combinations(map(abs,(p,a,b)),2)]
        assert all(e not in scopes for e in triples)
        scopes.update(triples)
    triples = set()
    for group in pivots.values():
        pos = [row for row in group if row[0]>0]
        neg = [row for row in group if row[0]<0]
        for a,b in product(pos,neg):
            names = sorted(abs(v) for row in (a,b) for v in row[1:])
            for triple in combinations(names,3):
                assert triple not in triples
                triples.add(triple)
    return len(scopes),len(triples)


def conditional_states():
    rng = Random(28094)
    rows,_,marks = rectangular_rows(4,2049)
    groups = defaultdict(list)
    for row in rows:
        groups[abs(row[0])].append(row)
    choice = choose_pair_phases(groups,marks)
    assert choice[1]==4 and choice[0]<=2
    law = CrossedPairLaw(ExteriorComponents(rows),choice)
    for _ in range(24):
        labels = {root:rng.randrange(2) for root in set(choice[3].values())}
        arbitrary = choose_pair_phases(groups,marks,labels)
        assert 2*arbitrary[0]<=arbitrary[1]
        varied = CrossedPairLaw(law.model,arbitrary)
        assert sum(varied.price(p,{}) for p in groups)==varied.mean*varied.denominator
    assert Q(1,64)+Q(1,1600)<Q(13,100)**2 and Q(27,100)<MAX_WRONG
    tested = 0
    for _ in range(40):
        p = rng.choice(sorted(groups))
        group = groups[p]
        roots = sorted({law.roots[abs(v)] for row in group for v in row[1:]})
        unknown = set(rng.sample(roots,rng.randrange(2,9)))
        if rng.randrange(2):
            unknown.update(law.roots[v] for edge in marks[p] for v in edge)
        fixed = {r:rng.randrange(2) for r in roots if r not in unknown}
        exact = []
        for vals in product(range(2),repeat=len(unknown)):
            complete = fixed|dict(zip(unknown,vals))
            rates = Counter()
            for k,a,b in group:
                active = all((law.bits[abs(v)]^complete[law.roots[abs(v)]])==(v<0) for v in (a,b))
                rates[k<0] += active
            exact.append(min(rates[0],rates[1]))
        assert Q(law.price(p,fixed),law.denominator)==Q(sum(exact),len(exact))
        tested += len(exact)
    return tested


def original_scores():
    scores = []
    for side in (4,8,12):
        rows,plant,marks = rectangular_rows(side,735303+side)
        pp,qq = geometry(rows)
        cost,word,law = crossed_pair_word(rows,marks)
        assert literal_score(rows,word)==cost<=law.mean<len(rows)*Q(3,32)
        assert law.wrong==side**2//4 and 2*law.collisions<=law.wrong
        # Choose a received gauge and use the same clauses for the new and the old readouts.
        baseline = []
        for seed in range(200):
            received,_ = transformed(rows,Random(2341+side+1000*seed))
            observed = ExteriorComponents(received)
            names = {v for group in observed.sites.values() for v in group}
            baseline = [literal_score(received,optimal_word(observed.rows,dict.fromkeys(names,b))) for b in (0,1)]
            if min(baseline)*32>=3*len(rows):
                break
        assert min(baseline)*32>=3*len(rows)
        raw,word,learned = crossed_pair_word(received)
        assert literal_score(received,word)==raw<=learned.mean<len(rows)*Q(3,32)
        assert learned.wrong==side**2//4
        assert all(law.roots[abs(a)]!=law.roots[abs(b)] for _,a,b in rows)
        scores.append((side,len(rows),pp,qq,law.wrong,learned.collisions,cost,raw,baseline))
    side = 8
    rows,_,_ = rectangular_rows(side,735303+side)
    native = []
    for dec in (False,True):
        flat = [r for g in print_native(rows,dec)[2] for r in g]
        received,_ = transformed(flat,Random(382+dec))
        loss,word,law = physical_crossed_pair_word(received)
        assert literal_score(received,word)==loss<=law.mean<len(rows)*Q(3,32)
        assert law.wrong==16
        native.append((len(received),loss))
    return scores,native


if __name__ == "__main__":
    print("local paired prices, attainable error ceiling and quarter-error mean",corner_prices(),flush=True)
    print("binary rectangles and direct conditional root words",anchors(),conditional_states(),flush=True)
    print("old geometry, discrepancies, learned word scores, references and full words",original_scores(),flush=True)
