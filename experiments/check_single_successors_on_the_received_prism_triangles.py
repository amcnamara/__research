"""Test every marker type and compare the one-cycle interpretation with independent counts."""
from collections import Counter
from itertools import permutations
from random import Random

import numpy as np
import networkx as nx

from check_all_three_addresses_on_the_fixed_pair_prism_guard import solve
from check_distant_marker_switch_with_the_measured_prism_bundles import carrier
from linear_positive_triples_on_a_programmable_prism import linear
from one_fixed_singleton_per_triangle_in_the_measured_prism import (
    F, EffectiveGraph, encode, moving, switched, vacancy_probe, bitset, two_names, Split)
from reading_triangle_choices_at_a_numbered_prism_marker import ChoiceCensus
from receiving_colored_prism_joins_from_numbered_measurements import ReceivedJoin
from rotations_of_two_routed_colors_at_ranked_prism_joins import RotationFactors
from the_error_threshold_at_seven_contacts_per_prism_flag import precision,decide
from unit_independent_sets_with_a_both_absent_prism_marker import calibrated_contacts,unit_contacts


def endpoint_probe(h,inverted):
    s = list(vacancy_probe(h).rows)
    j = 3*(h.n+1)
    a,b,c = s[j]
    assert (a,b,c)==tuple(range(9*(h.n+1)+1,9*(h.n+1)+4))
    s[0],s[j] = (a,c,b),s[0]
    return Split(s,inverted=inverted,by_color=True)


def sets(g):
    v = list(g)
    for mask in range(1<<len(v)):
        out = {u for j,u in enumerate(v) if mask>>j&1}
        if not any(a in out and b in out for a,b in g.edges()):
            yield out


def all_marks(h):
    direct = {frozenset(h.selection(s)) for s in h.direct()}
    rng = Random(7182)
    order = list(range(len(h.triples)))
    rng.shuffle(order)
    data = [tuple((k,100-x) for k,x in enumerate(h.triples[i])) for i in order]
    g = EffectiveGraph(data,0)
    choices = list(sets(g.effective))
    lifts = [g.lift(s) for s in choices]
    assert {frozenset(order[i] for i in row) for row in lifts}==direct
    # For each label in both shores read exactly the event identified by the contact.
    seen = set()
    for i,t in enumerate(data):
        edge = EffectiveGraph(data,i)
        for selected,labels in zip(choices,lifts,strict=True):
            assert (i in labels)==(bool(edge.support & selected)^edge.flip)
        p = F(sum(i in r for r in lifts),len(lifts))
        lo,hi = edge.bounds().refined
        assert lo<=p<=hi and hi-lo<F(1,2)
        seen.add((edge.mark[1],len(edge.support)))
    return seen


def compact():
    both = set()
    for enabled in (True,False):
        h = switched(enabled)
        both.update(all_marks(h))
        g = EffectiveGraph(h.triples,82)
        assert g.routes==1 and len(g.blocked)==int(not enabled)
        want = (1,2) if enabled else (2,0)
        for i in (0,1):
            expected = want[::-1] if i else want
            z,s = solve(h.triples,82-i,31+i)
            assert z==expected==ChoiceCensus(h.triples,82-i).counts
            assert all(row in [h.selection(x) for x in h.direct()] for row in s)
        for probe in (endpoint_probe,vacancy_probe):
            for sign in [True,False]:
                m = probe(h,sign)
                p = m.program
                assert p.advances(3) and linear(m.rows)
                for s in h.direct():
                    y = m.lift(bitset(h.selection(s)))
                    assert (y==p.default)==(not s)
                    w = p.ground(y,0)
                    a,b = p.prism().probe
                    required = 1 in s or (probe is vacancy_probe and 2 in s)
                    assert ((w>>a&1)^b)==required
    assert both=={(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1)}
    print("all 324 markers",sorted(both))
    # Include every permutation of the moving contacts on two or three triangles.
    count = Counter()
    for n in (4,6):
        for p in permutations(range(n)):
            if any(i//2==j//2 for i,j in enumerate(p)):
                continue
            h = moving(p)
            g = EffectiveGraph(h.triples,0)
            choices = {frozenset(g.lift(s)) for s in sets(g.effective)}
            assert choices=={frozenset(h.selection(x)) for x in h.direct()}
            count[n,g.routes,len(g.blocked)] += 1
    print("all moving permutations",sorted(count.items()))


def atlas():
    n = added = 0
    for graph in nx.graph_atlas_g():
        if not 3<=len(graph)<=6 or min(dict(graph.degree()).values())<2 or not nx.is_connected(graph):
            continue
        edges = list(graph.edges())
        h = encode(edges)
        g = EffectiveGraph(h.triples,9*h.n+1)
        assert g.routes==1 and not g.blocked and nx.is_isomorphic(g.effective,graph)
        assert g.raw.size()<=2*len(edges)
        assert max(len(g.raw[u][v]) for u,v in g.raw.edges())<=2
        assert [len(g.lift(s)) for s in sets(g.effective)]==[6*h.n]*sum(1 for _ in sets(graph))
        counts = ChoiceCensus(h.triples,9*h.n+1).counts
        yes = sum(bool(s.intersection(edges[0])) for s in sets(graph))
        assert counts==(sum(1 for _ in sets(graph))-yes,yes)
        n += 1
        added += g.raw.size()-len(edges)
    print("atlas inputs",n,"duplicates",added)


def examples():
    for graph,want in [(nx.complete_graph(8),(2,7)),(nx.complete_bipartite_graph(7,7),(128,127))]:
        old = unit_contacts(graph.edges())
        a,b = decide(old.triples,old.marker).bounds.refined
        assert a<=F(want[1],sum(want))<=b
        for one in (False,True):
            h = encode(graph.edges(),one_cycle=one)
            g = EffectiveGraph(h.triples,9*h.n)
            assert (g.routes==1)==one
            try:
                RotationFactors(h.triples,0)
            except ValueError as exc:
                assert "private color" in str(exc)
            else:
                raise AssertionError("all colors move here")
            for marker,target in [(0,want),(1,(8,1) if len(graph)==8 else (191,64))]:
                q = ChoiceCensus(h.triples,marker)
                assert target==q.counts
                r = EffectiveGraph(h.triples,marker)
                x,y = r.bounds().refined
                assert x<=F(target[1],sum(target))<=y and (y-x)/2<precision()[0]
            print("degree 7",len(graph),"triangles",h.n//3,"moving cycles",g.routes,
                  "max orbit",max(dict(g.raw.degree()).values()),"vacancy counts",want)


def amplified():
    for source,mass in [((),255),(((0,1),),30)]:
        for pair in [True,False]:
            edges = calibrated_contacts(2,source,2,4)
            if not pair:
                edges = [e for e in edges if 1 not in e]
            h = encode(edges)
            probe = vacancy_probe if pair else endpoint_probe
            for inverted in (False,True):
                p = probe(h,inverted)
                marker = p.rows[0][int(not inverted)]-1
                g = EffectiveGraph(h.triples,marker)
                assert g.routes==1 and g.flip==inverted and len(g.support)==1+pair
                assert p.program.advances(3) and linear(p.rows)
                if not inverted:
                    counts = Counter(bool(g.support & s) for s in sets(g.effective))
                    assert counts=={False:mass+64,True:(1+pair)*64}
                lo,hi = g.bounds().refined
                p1 = F(counts[True],sum(counts.values()))
                assert lo<=(1-p1 if inverted else p1)<=hi
                assert (hi-lo)/2 < (F(1,3) if pair else F(1,4))
            print("calibrated",source,"triangles",h.n//3,"marks",1+pair,
                  "physical XOR counts",counts[False],counts[True])


def replay(enabled,inverted):
    h = switched(enabled)
    p = vacancy_probe(h,inverted).program
    job,reader,obs,tap = carrier(p)
    model = ReceivedJoin(reader,{},obs,tap)
    g = EffectiveGraph(model.triples,model.marker)
    assert model.inverted==inverted and g.routes==1
    choices = list(sets(g.effective))
    labels = [g.lift(v) for v in choices]
    counts = tuple(sum((model.marker in x)==b for x in labels) for b in (0,1))
    scale = model.unit*model.fiber.lift_count
    assert model.unit==job.ground_factor and model.fiber.lift_count==1<<1439720
    odds = tuple(k//scale for k in model.floor_counts(counts))
    assert odds==((1,2) if enabled else (2,0))
    coin = g.bounds().coin(model)
    assert abs(coin.probability()-F(odds[1],sum(odds)))<=coin.error<F(1,4)
    assert two_names(model,Random(4621))==coin.draw(Random(4621))
    rng = Random(1223)
    for x in labels:
        word = model.lift(x,rng)
        n = model.law.N
        names = 1^np.unpackbits(np.frombuffer(word.to_bytes((30*n+7)//8,'little'),
                     dtype=np.uint8),bitorder='little')[:30*n]
        assert all(names[a-1]^names[b-1]==val for (a,b),val in obs)
        assert (names[tap[0]-1]^names[tap[1]-1])==((model.marker in x)^inverted)
        spin = int.from_bytes(np.packbits(names.reshape(n,30).sum(axis=1)%2,
                               bitorder='little').tobytes(),'little')
        assert model.law.energy(spin)==model.law.floor
    print("shuffled disjoint comparisons",len(obs),tap,inverted,odds,float(coin.probability()))


if __name__=="__main__":
    compact()
    atlas()
    examples()
    amplified()
    for invert in (False,True):
        for on in (True,False):
            replay(on,invert)
