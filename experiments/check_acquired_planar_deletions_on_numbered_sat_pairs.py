"""Score both original native streams after planarizing joined nonplanar eight-site blocks."""

from itertools import product
from pathlib import Path
from random import Random
from struct import iter_unpack
from tempfile import TemporaryDirectory

import networkx as nx

from acquiring_planar_deletions_on_numbered_sat_pairs import clique_omissions, split_numbered_file
from bank_conflicts_on_received_numbered_sat_stars import numbered_bank_pair
from charging_active_cycles_when_choosing_numbered_sat_banks import conditional_numbered_pair
from check_packed_numbered_words_on_physical_sat_conflicts import write_native
from check_received_rectangles_on_corrupted_signed_sat_rows import full_scores
from matching_individual_pairs_on_linear_signed_sat_stars import CoupledLoss
from matching_projected_tables_on_numbered_sat_squares import matched_numbered_pair
from packed_numbered_words_on_physical_sat_conflicts import PackedNative
from sweeping_planar_orders_for_two_native_sat_words import (
    active_instance, ordered_numbered_file, planar_order, sweep,
)


EDGES = [tuple(map(int,s)) for s in '01 02 03 05 06 12 13 14 16 17 23 25 26 35 36 37 46 47 67'.split()]
ODD = {(1,2),(1,3),(1,6),(2,3),(2,5),(3,5)}
REJECTED = {(3,6),(4,7),(6,7)}


def joined_stars(tiles, repeats=4):
    """Each sign bank has fourteen independent lanes and a link to the next pivot group."""
    fresh = 1+8*28*tiles
    def link():
        nonlocal fresh
        e = fresh,fresh+1
        fresh += 2
        return e
    groups = []
    previous = link()
    for t in range(tiles):
        specs = [(a,b,(a,b) in ODD,repeats) for a,b in EDGES]
        if t+1<tiles:
            specs.extend(((4,8,False,1),(6,10,False,1)))
        for a,b,odd,multiplicity in specs:
            banks = [[],[]]
            for lane in range(28):
                start = 1+8*(tiles*lane+t)
                banks[lane//14].append((start+a,start+b,odd))
            following = link()
            banks[0].append((*previous,0))
            banks[1].append((*following,1))
            groups.append((banks,multiplicity))
            previous = following
    rows = []
    for banks,multiplicity in groups:
        for j in range(multiplicity):
            for bank,pairs in enumerate(banks):
                for u,v,desired in pairs:
                    first = j%2
                    second = first^1^desired
                    rows.append(((-fresh if bank else fresh),(-u if first else u),(-v if second else v)))
            fresh += 1
    return rows


def graph_control():
    g = nx.Graph()
    g.add_weighted_edges_from((a,b,1) for a,b in EDGES)
    assert nx.node_connectivity(g)==3
    singles = set()
    for e in EDGES:
        h = g.copy()
        h.remove_edge(*e)
        if nx.check_planarity(h)[0]:
            singles.add(e)
    assert singles=={(0,1),(0,6),(1,2),(2,6)}
    kept = nx.Graph()
    gone = set()
    for e in EDGES:
        kept.add_edge(*e)
        if not nx.check_planarity(kept)[0]:
            kept.remove_edge(*e)
            gone.add(e)
    def loss(word):
        return sum((word[u]^word[v])!=int(tuple(sorted((u,v))) in ODD) for u,v in kept.edges)
    assert gone==REJECTED and min(map(loss,product(range(2),repeat=8)))==5
    assert len(clique_omissions(g))==1
    print('Single-edge planarizers',sorted(singles),'greedy',sorted(gone),'signed kept optimum 5',flush=True)
    for u,v in singles:
        g[u][v]['weight']=100
    weighted = clique_omissions(g)
    assert 1<sum(g[u][v]['weight'] for u,v in weighted)<100
    k33 = nx.complete_bipartite_graph(3,3)
    k33.remove_edge(0,3)
    assert nx.check_planarity(k33)[0]
    k33.add_edges_from(((0,6),(6,3)))
    nx.set_edge_attributes(k33,1,'weight')
    assert not nx.check_planarity(k33)[0] and len(clique_omissions(k33))==1
    print('Costly single-edge options, selected',sorted(weighted),'and nonadjacent-terminal control',flush=True)


def clique_chains():
    rng = Random(431)
    for tiles in (2,4,8,16):
        graph = nx.Graph()
        for t in range(tiles):
            graph.add_weighted_edges_from((8*t+a,8*t+b,4) for a,b in EDGES)
            if t+1<tiles:
                graph.add_weighted_edges_from(((8*t+4,8*t+8,1),(8*t+6,8*t+10,1)))
        assert nx.is_biconnected(graph)
        names = list(graph)
        rng.shuffle(names)
        received = nx.relabel_nodes(graph,dict(zip(sorted(graph),names)))
        repairs = clique_omissions(received)
        assert len(repairs)==tiles and sum(received[u][v]['weight'] for u,v in repairs)==4*tiles
        print('Renamed single biconnected lane, blocks/optimum deletion weight',tiles,4*tiles,flush=True)


def literal_files(folder, tiles):
    rows = joined_stars(tiles)
    p = len(rows)//30
    for decorated in (False,True):
        file = folder/'clique-blocks.rows'
        digest = write_native(file,rows,decorated)
        wire = PackedNative(file)
        raw = wire.raw.rows
        records = []
        for bank in (0,1):
            z = {abs(pivot):bank for pivot,_,_ in raw}
            for label,kwargs in [('greedy',{'greedy_planar':True}),('edge clique',{'planarizer':clique_omissions})]:
                graph,counts,fields,bits,A,B = active_instance(raw,z,**kwargs)
                trial = sweep(graph,counts,fields,bits,A,B,planar_order(graph,weighted=True))
                assert B==0
                k = trial.omitted_weight
                if label=='greedy':
                    assert k>=3*14*4*tiles and A>=5*14*4*tiles and 8*(k+A)>45*p
                else:
                    assert k==14*4*tiles
                records.append((bank,label,k,A,trial.cutwidth,trial.field_bound,trial.fixed_costs))
        prior = ordered_numbered_file(file)
        result = split_numbered_file(file,incumbent=prior)
        def scored(record):
            return tuple(word.score(wire.rows) for word,_ in record[2])
        printed = tuple(iter_unpack('<iii',wire.rows))
        baselines = {label: full_scores(printed,solver(printed)) for label,solver in (
            ('full fork',lambda clauses: matched_numbered_pair(clauses,4)),
            ('conflict bank',numbered_bank_pair), ('active cycles',conditional_numbered_pair))}
        names = {abs(v) for _,a,b in raw for v in (a,b)}
        banks = [[[(a,b) for pivot,a,b in raw[j:j+30] if (pivot<0)==side] for side in (False,True)]
                 for j in range(0,len(raw),30)]
        products = []
        for reverse in (False,True):
            law = CoupledLoss(banks,names,{})
            if reverse:
                law.roots.reverse()
            x = law.fill(False)[0]
            products.append(tuple(wire.word(x,c)[0].score(wire.rows) for c in (0,1)))
        positive_sites = {abs(v) for pivot,a,b in raw if pivot>0 for v in (a,b)}
        by_bank = {v:int(v not in positive_sites) for v in names}
        simple = tuple(wire.word(by_bank,c)[0].score(wire.rows) for c in (0,1))
        assert max(simple)<=p
        print('Native blocks',tiles,'P',p,'rows',len(wire.rows),digest,'old/new',scored(prior),scored(result),
              'products',products,'one-bank names',simple,'other public returns',baselines,'measured',records,flush=True)


if __name__=='__main__':
    graph_control()
    clique_chains()
    with TemporaryDirectory() as directory:
        literal_files(Path(directory),1)
        literal_files(Path(directory),2)
