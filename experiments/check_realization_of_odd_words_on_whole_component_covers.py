"""Check whole signed cover words, exact full marginals, local views and verifier losses."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

import networkx as nx

from check_deterministic_star_sampling_on_separated_banks import star
from check_sat_loss_at_five_row_junctions import print_native
from check_small_components_of_the_balanced_exterior import pad
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from check_whole_component_pivot_laws import complete_corner_model, cycle_clique
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from realizing_odd_words_on_covers_of_whole_components import (
    decoded_odd_word, honest_cover, identical_charge, multiplicity_account, native_decoded_word,
    twist_backtrace, twisted_cover,
)
from spreading_whole_compact_components import WholeComponentCover
from whole_component_pivot_laws import joint_odd_law, model_from_rows, phase


def graph_cycles(graph,half):
    pivots = {frozenset(edge):i+1 for i,edge in enumerate(graph.edges)}
    fresh = 1+len(pivots)
    rows = []
    for u in sorted(graph):
        mates = sorted(graph[u])
        for j,v in enumerate(mates):
            p = pivots[frozenset((u,v))]
            rows.append((p if rows else -p,fresh+j,fresh+(j+1)%len(mates)))
        fresh += len(mates)
    return model_from_rows(pad(rows,pivots.values(),fresh,half),half)


def full_marginals():
    records = []
    for source in (cycle_clique(3,True,15),graph_cycles(nx.petersen_graph(),2)):
        assert joint_odd_law(source) == (None,None)
        for complete in (False,True):
            cover,word,K,merges = honest_cover(source,complete=complete)
            assert cover.layers == K and nx.is_connected(cover.graph)
            assert literal_score(cover.print_rows(),word) == 0
            deficient = 0
            for c,sites in source.sites.items():
                empirical = Counter(tuple(word[cover.lifted_name(v,j)] for v in sites) for j in range(K))
                if len(empirical) != 2**len(sites):
                    deficient += 1
                else:
                    assert set(empirical.values()) == {K//2**len(sites)}
                for row in source.by_component[c]:
                    a,b = map(abs,row[1:])
                    pairs = Counter((word[cover.lifted_name(a,j)],word[cover.lifted_name(b,j)]) for j in range(K))
                    assert len(pairs) == 4 and set(pairs.values()) == {K//4}
            assert bool(deficient) != complete
            records.append((len(source.rows),complete,K,merges,deficient))
    tree = star(1)
    cover,word,K,merges = honest_cover(tree,complete=True)
    assert (cover.layers,K,merges) == (1,4,0)
    return records


def sharp_socket_and_gap(rng):
    base = complete_corner_model()
    A,word,_,_ = honest_cover(base,complete=True)
    assert A.layers == 4 and literal_score(A.print_rows(),word) == 0
    results = []
    for k in (2,3,4,5):
        T = twisted_cover(base,k)
        ((p,c),images), = [(key,ij) for key,ij in T.perms.items() if ij != list(range(k))]
        target = next(row for row in base.by_component[c] if abs(row[0]) == p)
        assignments = {}
        for j in range(k):
            active = j%2
            opposite = False
            for pp,cc,(lit,a,b) in T.slots:
                if pp != p:
                    continue
                if cc == c:
                    critical = active
                elif (lit > 0) != (target[0] > 0) and not opposite:
                    critical = active
                    opposite = True
                else:
                    critical = 0
                assignments[abs(a),j] = int(a < 0) ^ (1-critical)
                assignments[abs(b),j] = int(b < 0)
        ext = {T.lifted_name(v,j):bit for (v,j),bit in assignments.items()}
        new_word = optimal_word(T.print_rows(),ext)
        value = literal_score(T.print_rows(),new_word)
        old,old_cost = twist_backtrace(T,new_word)
        assert value == k*50-k//2 and old_cost == literal_score(base.rows,old) == 50
        identity = WholeComponentCover(base,k)
        for _ in range(4):
            arbitrary = {abs(v):rng.randrange(2) for row in T.print_rows() for v in row}
            lhs = literal_score(identity.print_rows(),arbitrary)
            rhs = literal_score(T.print_rows(),arbitrary)
            assert abs(lhs-rhs) <= k//2
            assert twist_backtrace(T,arbitrary)[1]*k <= rhs+k//2
        results.append((k,value,old_cost))
    # An implicit complete 15+15 corner table has an exact optimum for every old exterior word.
    d = 15
    patterns = 4**(2*d)
    base_loss = sum(min(i,j)*comb(d,i)*comb(d,j)*3**(2*d-i-j)
                    for i,j in product(range(d+1),repeat=2))
    assert F(base_loss,2*d*patterns) == F(27065987806868645,288230376151711744)
    assert 32*(4*base_loss-2) > 3*(8*d*patterns)
    return results,(2*d*patterns,4*base_loss-2,8*d*patterns)


def layers_and_balls(rng):
    source = graph_cycles(nx.petersen_graph(),2)
    A,_,_,_ = honest_cover(source,complete=True)
    T = twisted_cover(source,A.layers)
    assert nx.girth(source.interaction) == 10
    tested = 0
    for cover in (A,T):
        for v in cover.graph:
            ball = nx.ego_graph(cover.graph,v,radius=4)
            ideal = nx.ego_graph(source.interaction,v[0],radius=4)
            assert len(ball) == len(ideal) == len({x for x,j in ball})
            assert {frozenset((x[0],y[0])) for x,y in ball.edges} == {frozenset(e) for e in ideal.edges}
            tested += 1
        projected = Counter(tuple((1 if v > 0 else -1)*((abs(v)-1)//cover.layers+1) for v in row)
                            for row in cover.print_rows())
        assert projected == Counter({r:cover.layers for r in source.rows})
    chosen = rng.sample([v for v in A.graph if v[0] < 0],11)
    for mask in range(1 << len(chosen)):
        selected = {v for i,v in enumerate(chosen) if (mask >> i)&1}
        total,levels = multiplicity_account(A,selected)
        assert sum(n for n,_ in levels) == len(selected)
        assert 4*total <= 6*sum(d for _,d in levels)
        literal = sum(sum(u in selected for u in A.graph[p]) for p in A.graph if p[0]>0 and
                      sum(u in selected for u in A.graph[p]) >= 2)
        assert total == literal
    sharp = WholeComponentCover(star(15),29)
    cs = sorted(sharp.model.sites)
    selected = {(cs[0],j) for j in range(29)} | {(c,j) for j,c in enumerate(cs[1:])}
    total,levels = multiplicity_account(sharp,selected)
    assert total == 58 and sum(d for _,d in levels) == 30
    return tested,source.interaction.number_of_nodes(),2**len(chosen),(total,30)


def exact_local_sweep(cover):
    """Start with fair independent pivots, optimize every named exterior component, then reoptimize pivots."""
    menus = {}
    for c,rows in cover.model.by_component.items():
        sites = cover.model.sites[c]
        choices = []
        for bits in product(range(2),repeat=len(sites)):
            word = dict(zip(sites,bits,strict=True))
            choices.append(tuple(word[abs(a)] == (a < 0) and word[abs(b)] == (b < 0) for _,a,b in rows))
        for boundary in product(range(2),repeat=len(rows)):
            mask = tuple(x == (p < 0) for x,(p,_,_) in zip(boundary,rows,strict=True))
            menus[c,boundary] = min(choices,key=lambda flags:sum(a and b for a,b in zip(mask,flags,strict=True)))
    total = F()
    samples = 0
    for p in (node for node in cover.graph if node[0] > 0):
        relatives = []
        relevant = set()
        for c,j in cover.graph[p]:
            lookup = {q:i for q,i in cover.graph[c,j]}
            rows = cover.model.by_component[c]
            used = tuple((abs(z),lookup[abs(z)]) for z,_,_ in rows)
            index = used.index(p)
            relatives.append((c,used,index,rows[index][0] > 0))
            relevant.update(used)
        variables = sorted(relevant)
        lost = 0
        for bits in product(range(2),repeat=len(variables)):
            initial = dict(zip(variables,bits,strict=True))
            counts = [0,0]
            for c,used,j,sign in relatives:
                counts[sign] += menus[c,tuple(initial[v] for v in used)][j]
            lost += min(counts)
        total += F(lost,2**len(variables))
        samples += 2**len(variables)
    return total,samples


def local_sweeps():
    graph = nx.complete_graph(5)
    pivots = {frozenset(edge):i+1 for i,edge in enumerate(graph.edges)}
    fresh = 1+len(pivots)
    rows = []
    for u in graph:
        for j,v in enumerate(sorted(graph[u])):
            p = pivots[frozenset((u,v))]
            rows.append((p if u < v else -p, -fresh if j & 1 else fresh,
                         -(fresh+1) if j & 2 else fresh+1))
        fresh += 2
    model = model_from_rows(pad(rows,pivots.values(),fresh,3),3)
    assert nx.girth(model.interaction) == 6
    A,_,_,_ = honest_cover(model,complete=True)
    T = twisted_cover(model,A.layers)
    got = [exact_local_sweep(c) for c in (A,T)]
    assert got[0] == got[1] and got[0][0] > 0
    return len(model.rows),A.layers,got[0]


def charged_native(rng):
    base = cycle_clique(3,True,15)
    A,word,_,_ = honest_cover(base)
    augmented,cores = identical_charge(A,nx.complete_graph(4))
    rows = augmented.print_rows()
    assert joint_odd_law(model_from_rows(rows)) == (None,None)
    old_names = set(word)
    extended = word | {abs(v):1 for row in rows for v in row if abs(v) not in old_names}
    assert literal_score(rows,extended) == 0
    before = []
    for _ in range(12):
        renumbered,_ = transformed(rows,rng)
        out,cost,initial,defects = decoded_odd_word(renumbered)
        assert len(defects) == A.layers and literal_score(renumbered,out) == cost == 0
        before.append(initial)
    assert max(before) > 0
    copies = []
    for decorated in (False,True):
        rr = [r for block in print_native(rows,decorated)[2] for r in block]
        hidden,_ = transformed(rr,rng)
        output,cost,initial,defects = native_decoded_word(hidden)
        assert len(defects) == A.layers and literal_score(hidden,output) == cost == 0
        copies.append((len(hidden),len(output),initial,cost))
    return len(rows),len(cores),before,copies


if __name__ == "__main__":
    rng = Random(248629)
    print("Connected exact component marginals and smaller row-fair lifts",full_marginals(),flush=True)
    print("Sharp single-socket optima and the implicit full 15+15 floor",sharp_socket_and_gap(rng),flush=True)
    print("All rooted signed factor balls, multiplicity sets and sharp 30-slot factor",layers_and_balls(rng),flush=True)
    print("Exact scores after two local optimization steps on both covers",local_sweeps(),flush=True)
    print("Hidden globally charged prints and original decoded words",charged_native(rng),flush=True)
