"""Exact small fibers, returned-frame sampling and marked-site counts on sparse Walsh inputs."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random
from unittest.mock import patch

import networkx as nx

from check_recovering_signed_five_row_paths import literal_loss,scramble
from sampling_sparse_klein_walsh_returns import (
    SparseKleinWalshLaw,corrected_chart_bounds,pinned_chart_bounds,recover_klein_gauge)
from sampling_the_bipartite_hadamard_source import MASK,bent_phases,power_sum,relative_edge
from sampling_walsh_sources_with_two_sheet_twists import permute_raw,transported_walsh_source
from walsh_transport_on_four_sheet_expanders import WalshOrbitCertificate,klein_actions


def components(vertices,neighbors):
    rest = set(vertices)
    while rest:
        current = {rest.pop()}
        pending = list(current)
        while pending:
            new = rest.intersection(neighbors[pending.pop()])
            rest.difference_update(new)
            current.update(new)
            pending.extend(new)
        yield frozenset(current)


def exact_gas(neighbors,activity,*args,**kwargs):
    total = F(0)
    for mask in range(1<<len(neighbors)):
        occupied = [i for i in range(len(neighbors)) if (mask>>i)&1]
        total += prod(activity(c) for c in components(occupied,neighbors))
    return total,total


def marked_counts():
    cycle = ((0,1),(1,2),(2,3),(3,0))
    def mass(word):
        return prod(F(1,2**abs(word[u]-word[v])) for u,v in cycle)
    class SmallFlat:
        shores = (0,1,0,1)
        phases = ((0,0),(1,1),(2,2))
        neighbors = tuple(((v+1)%4,(v-1)%4) for v in range(4))
        def restricted_activity(self,phase,component,background,forbidden):
            if len(component)>2 or component & background:
                return F(0)
            root = phase[0]
            total = F(0)
            sites = sorted(component)
            for values in product(set(range(3))-{root},repeat=len(sites)):
                word = [root]*4
                for v,x in zip(sites,values):
                    word[v] = x
                if all(word[v]!=forbidden.get(v) for v in sites):
                    total += mass(word)
            return total
    law = SmallFlat()
    words = tuple(product(range(3),repeat=4))
    capped = {p:[w for w in words if all(len(c)<=2 for c in
               components([i for i in range(4) if w[i]!=p[0]],law.neighbors))] for p in law.phases}
    checks = 0
    for p in law.phases:
        for pins in product((None,0,1,2),repeat=4):
            pinned = {v:y for v,y in enumerate(pins) if y is not None}
            z = sum(mass(w) for w in capped[p] if all(w[v]==y for v,y in pinned.items()))
            assert pinned_chart_bounds(law,p,pinned,0,exact_gas)==(z,z)
            checks += 1
    for index in range(7):
        def weight(w):
            return F(1+(w[0]+2*w[1]+index)%5,2+(w[1]+w[2]+index)%3)
        total = sum(mass(w)*weight(w) for p in law.phases for w in capped[p])
        assert corrected_chart_bounds(law,(0,1,2),range(3),weight,0,exact_gas)==(total,total)
    return checks,7


def exact_menus_and_rejection():
    # Two omitted edges share vertex 1. Pin its magnitude, retaining both original orientations.
    words = tuple(product(range(6),repeat=4))
    flat = {w:F(1,2**abs(w[2]//2-w[3]//2)) for w in words}
    true = {w:f*F(1+(w[0]//2+w[1]//2)%3,3)*F(1+(w[1]//2+2*(w[2]//2))%3,3)
            for w,f in flat.items()}
    total = sum(true.values())
    combined = {}
    for pin in range(3):
        part = {w:f*F(1+(w[0]//2+pin)%3,3)*F(1+(pin+2*(w[2]//2))%3,3)
                for w,f in flat.items() if w[1]//2==pin}
        weight = sum(true[w] for w in part)/total
        z = sum(part.values())
        combined.update((w,weight*p/z) for w,p in part.items())
    assert all(combined[w]==p/total for w,p in true.items())
    sumflat = sum(flat.values())
    accepted = {w:(flat[w]/sumflat)*true[w]/(9*flat[w]) for w in words}
    normalizer = sum(accepted.values())
    assert all(a/normalizer==true[w]/total for w,a in accepted.items())
    return len(combined),len(accepted)


def projected_cuts():
    rng = Random(913001)
    graph = nx.cycle_graph(6)
    neighbors = tuple(tuple(graph[v]) for v in range(6))
    maps = [tuple(i+1 for i in a) for a in klein_actions()]
    edges = tuple(graph.edges())
    mixed = total = 0
    for trial in range(32):
        codes = [rng.randrange(4) for e in edges]
        received = [(u,v,1,2,maps[c]) for (u,v),c in zip(edges,codes)]
        gauges,wrong,costs = recover_klein_gauge(neighbors,received)
        _,exact,_ = recover_klein_gauge(neighbors,received,gap=F(1))
        k = min(sum((g[u]^g[v])!=c for (u,v),c in zip(edges,codes))
                for rest in product(range(4),repeat=5) for g in [(0,*rest)])
        assert len(exact)==k<=len(wrong)<=sum(costs)<=2*k
        assert len(wrong)==sum(maps.index(gauges[u])^maps.index(gauges[v])!=c
                               for (u,v),c in zip(edges,codes))
        mixed += len(wrong)>k
        total += 4**5
    return total,mixed


def expander_gauges():
    rng = Random(184300)
    graph = nx.complete_bipartite_graph(4,4)
    neighbors = tuple(tuple(graph[v]) for v in range(8))
    maps = [tuple(i+1 for i in a) for a in klein_actions()]
    above = improved = 0
    for _ in range(16):
        codes = {(u,v):rng.randrange(4) for u,v in graph.edges()}
        received = [(u,v,1,2,maps[c]) for (u,v),c in codes.items()]
        _,before,_ = recover_klein_gauge(neighbors,received)
        _,after,_ = recover_klein_gauge(neighbors,received,gap=F(4))
        def shore_optimum(char):
            width = 2 if char else 4
            best = 0
            for tail in product(range(width),repeat=3):
                word = (0,*tail)
                satisfied = 0
                for v in range(4,8):
                    counts = [0]*width
                    for u,c in enumerate(word):
                        label = codes[u,v]
                        counts[c^((label&char).bit_count()%2 if char else label)] += 1
                    satisfied += max(counts)
                best = max(best,satisfied)
            return 16-best
        minimum = shore_optimum(0)
        characters = [shore_optimum(bit) for bit in (1,2,3)]
        lower = max(max(characters),(sum(characters)+1)//2)
        assert lower<=minimum==len(after)<=len(before)
        above += minimum>lower
        improved += len(before)>minimum
    assert above and improved
    return 16*4**3,above,improved


def sparse_rows():
    graph = nx.complete_bipartite_graph(6,6)
    actions = klein_actions()
    return transported_walsh_source(graph,{(0,6):actions[1],(1,7):actions[2]})


def sparse_scores():
    rows = sparse_rows()
    cert = WalshOrbitCertificate(rows)
    assert not cert.fixed
    law = SparseKleinWalshLaw(rows)
    assert len(law.disputed)==2
    rng = Random(99211)
    # Price the actual chart-to-native coordinate map both on random and saturated atoms.
    known = bent_phases()
    tested = 0
    for i in range(40):
        phase = rng.choice(known)
        chart = tuple(phase[s]^(rng.randrange(2)*MASK) for s in law.shores) if i%2 else tuple(
            rng.getrandbits(32) for _ in law.blocks)
        raw = tuple(permute_raw(x,p) for x,p in zip(chart,law.to_native))
        matched = set(law.disputed)
        pairs = []
        for u,v,_,_ in law.edges:
            native = abs(law.edge_score(u,v,raw[u],raw[v]))
            flat = abs(power_sum(chart[u],chart[v]))
            if (u,v) not in matched:
                assert native==flat
            pairs.append((native,flat))
            tested += 1
        ratio = prod(relative_edge(F(1,2),a)/relative_edge(F(1,2),b) for a,b in pairs)
        old = law.ratio
        law.ratio = F(1,2)
        assert law.correction(chart,raw)==ratio
        law.ratio = old
    # A directly evaluated singleton restriction removes exactly its two oriented words.
    phase = known[0]
    law.flat.ratio = F(1,2)
    expected = law.flat.activity(phase,frozenset({0}))
    for value in (1,3,13,77):
        mass = law.flat.component_term(phase,(0,),(value,))
        assert law.flat.restricted_activity(phase,frozenset({0}),frozenset(),{0:value})==expected-mass
    flat_rows = transported_walsh_source(nx.complete_bipartite_graph(6,6),{})
    control = SparseKleinWalshLaw(flat_rows)
    _,(lo,hi) = control.partition_factors(F(1,1<<2048))
    assert not control.disputed and lo==448 and hi/lo<=1+F(1,1<<2048)
    return law.bit_minima,len(law.disputed),tested


def microscopic(decorated):
    rows = sparse_rows()
    rng = Random(33908+decorated)
    printed,rename = scramble(rows,decorated,rng)
    law = SparseKleinWalshLaw.from_printed(printed)
    assert len(law.disputed)<=4
    coins = []
    def recorded(probability,rng):
        assert law.floor**2<=probability<=1
        coins.append(probability)
        # Force one possible rejection and one possible acceptance at the original temperature.
        return probability==1 or len(coins)>1
    with patch("sampling_sparse_klein_walsh_returns.bernoulli",side_effect=recorded):
        word = law.sample_with_edge_budget(len(law.disputed),rng)
    assert len(coins)==2
    old = {v:word[abs(rename(v))]^(rename(v)<0) for row in rows for v in map(abs,row)}
    score = literal_loss(printed,word)
    assert literal_loss(rows,old)==score>3*len(rows)//32
    return len(printed),len(word),score,len(law.disputed)


if __name__=="__main__":
    print("pinned projective chart counts and weighted endpoint sums",marked_counts(),flush=True)
    print("exact interface mixtures and normalized accepted atoms",exact_menus_and_rejection(),flush=True)
    print("exhaustive four-valued gauges and split projections above optimum",projected_cuts(),flush=True)
    print("expander gauge assignments, strict character lower bounds and repaired gauges",expander_gauges(),flush=True)
    print("sparse character minima, joint disputes, literal Walsh scores",sparse_scores(),flush=True)
    for decorated in (False,True):
        print("forced positive-probability full trace, decoration",decorated,microscopic(decorated),flush=True)
