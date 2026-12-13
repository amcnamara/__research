"""Recognize a growing family of physically marked but constant matching labels."""

from collections import Counter
from itertools import product
from random import Random
from types import SimpleNamespace

import networkx as nx
from check_signed_continuations_on_numbered_prism_ports import minima
from feasible_parity_rank_for_planar_prism_matchings import AttainedReference, AttainedShore, eligible_graph, projected_plane, attained
from joining_planar_prism_matching_regions_at_recovered_edge_cuts import JoinedShore

from check_conditional_weights_of_signed_prism_matching_ports import (
    PairedBundles, received_bundles, signed_price, stream_digest,
)
from check_recovered_prism_matchings_with_a_third_port_use import (
    NumberedCyclicSAT, PlaneMatchingReference, PlaneShore, SignedPlane, edge, reduce_equations,
    physical_pins, grid_weight, COLD_CELL, independent_set_print, triangle_rich_cubic,
    physical_port_equations, paired_parity, physical_spin_check, rejected, checked_repeated_words,
)


def black_triangles(base):
    """One entire shore becomes triangles. Keep the other shore unchanged."""
    colors = nx.bipartite.color(base)
    white,black = [[v for v in sorted(base) if colors[v]==b] for b in range(2)]
    assert len(white)==len(black)
    small = {v:i for i,v in enumerate(white)}
    selected = base.graph.get("nominations") or nx.bipartite.maximum_matching(base,top_nodes=black)
    graph = nx.Graph()
    graph.add_nodes_from(range(4*len(white)))
    rings = []
    first = {}
    for i,v in enumerate(black):
        triangle = tuple(len(white)+3*i+j for j in range(3))
        rings.append(triangle)
        nx.add_cycle(graph,triangle)
        for j,w in enumerate(sorted(base[v])):
            graph.add_edge(triangle[j],small[w])
            if selected[v]==w:
                a,b,c,d = triangle[j],small[w],triangle[(j+1)%3],triangle[(j+2)%3]
                first.update({a:b,b:a,c:d,d:c})
                rings[-1] = (a,b,c,d)
    rings.sort(key=lambda r:r[1])
    return graph,first,rings


def source(base,*,relay=False,offset=False,live=False):
    graph,first,rings = black_triangles(base)
    k = len(graph)
    side = max(4,2*((k+int(relay)+5)//6))
    prism = nx.circular_ladder_graph(side)
    color = nx.bipartite.color(prism)
    ends = list(prism.edges)
    law = SimpleNamespace(n=len(prism),ends=ends)
    old = sum(c<<i for i,c in color.items())
    comparisons = []
    taps = [[] for _ in rings[1:]]
    for j in (0,1):
        def digit(v,p):
            return len(prism)+12*v+(0 if color[ends[v][0]]^j else 5)+p
        ports = {}
        for u in graph:
            order = [first[u],*sorted(set(graph[u])-{first[u]})]
            for v,p in zip(order,(3,5,6),strict=True):
                ports[u,v] = digit(u,p)
        for u,v in graph.edges:
            if not j and relay and (u,v)==(0,first[0]):
                comparisons.extend(((ports[u,v],digit(k,3),0),(ports[v,u],digit(k,4),0)))
            else:
                comparisons.append((ports[u,v],ports[v,u],0))
        for i,(here,after) in enumerate(zip(rings[:-1],rings[1:],strict=True)):
            ids = (here[0],here[2],after[1],after[3])
            if live and i==1:
                ids = (rings[0][3],rings[1][0],rings[2][1])
            taps[i].extend(digit(v,4) for v in ids)
        if not j:
            probe = digit(0,4)
    if live:
        taps[0],taps[1] = taps[1],taps[0]
    if offset:
        taps[0].append(next(v for v in prism if color[v]==0))
    return prism,law,old,comparisons,taps,probe


def typed(data,first_sign=0):
    _,_,_,pairs,taps,_ = data
    return [(0,1<<u|1<<v,b) for u,v,b in pairs]+[
        (0,sum(1<<x for x in row),int(i==0)*first_sign) for i,row in enumerate(taps)]


def physical(data,case,sign=0):
    _,_,_,pairs,taps,probe=data
    obs = physical_port_equations(case,pairs)
    for i,row in enumerate(taps):
        obs += paired_parity(case,row,sign*int(i==0))
    names,offset = physical_spin_check(case,(probe,),0)
    obs += tuple(((names[i],names[i+1]),offset if i==0 else 0) for i in range(0,28,2))
    used = [a for p,_ in obs for a in p]
    assert len(set(used))==2*len(obs) and set(used).isdisjoint(names[-2:])
    return obs,names[-2:]


def literal_sectors(ref,bundles,obs,query):
    """No port tables. Test complete interior bits as soon as all involved edges are assigned."""
    system = PairedBundles(bundles,obs)
    assert all(len(names)==30 for names,_ in bundles)
    n = len(ref.old)
    blocks = []
    for mask,b in system.checks:
        support = {i for i in range(len(ref.ends)) if mask>>(n+12*i)&4095}
        blocks.append((support,mask,b))
    order,ready = [],[]
    while len(order)<len(ref.ends):
        done = set(order)
        def priority(v):
            costs = [len(s-done) for s,_,_ in blocks if v in s]
            return (costs.count(1),costs.count(2),len(costs),-v)
        i = max(set(range(len(ref.ends)))-done,key=priority)
        order.append(i)
        ready.append([(m,b) for s,m,b in blocks if s-done=={i}])
    counts = Counter()
    for x in (ref.spins.shore,ref.spins.shore^((1<<n)-1)):
        if any((x&m).bit_count()%2!=b for s,m,b in blocks if not s):
            continue
        choices = []
        for i in order:
            u,v = ref.ends[i]
            choices.append([w<<(n+12*i) for w in minima(x>>u&1,x>>v&1)])

        def visit(depth,word):
            if depth == len(choices):
                ext = system.section(word)
                assert all(system.character(ext,(v,)) is None for v in query)
                counts[x,system.character(ext,query)] += 1
            else:
                for w in choices[depth]:
                    if all(((word|w)&m).bit_count()%2==b for m,b in ready[depth]):
                        visit(depth+1,word|w)
        visit(0,x)
    return counts,system.dimension


def make(decorated):
    data = source(nx.cubical_graph(),relay=True)
    rich,_ = triangle_rich_cubic(data[0])
    case = independent_set_print(rich,decorated,repeats=1,seed=38070+decorated)
    pins = physical_pins(case,case.frame(0,Random(403)))
    return case,NumberedCyclicSAT(case.native.printed),pins,2*len(rich)+31


def disconnected(reader,case,pins,weight):
    # Give the two previously free interiors a joint private bit. It has weights 4 and 1.
    data = source(nx.cubical_graph())
    _,law,old,pairs,_,_ = data
    for side in (0,1):
        def pos(i):
            return law.n+12*i+(3 if (old>>law.ends[i][0]&1)^side else 8)
        pairs.append((pos(16),pos(17),0))
    obs,probe = physical(data,case)
    model = AttainedReference(reader,pins,obs,weight=weight,limit=0)
    counts,k = literal_sectors(model.ref,received_bundles(reader.native,model.ref),obs,probe)
    assert sorted(sh.mass() for sh in model.shores)==[45,45]
    assert all(nx.number_connected_components(sh.graph)==2 for sh in model.shores)
    assert sum(c for (_,bit),c in counts.items() if bit)==60 and counts.total()==90
    assert model.fiber.lift_count==1<<k
    print("disconnected",len(obs),counts,k,flush=True)


def physical_test(decorated,preloaded=None):
    case,reader,pins,R = preloaded or make(decorated)
    print("physical",decorated,len(case.native.printed),stream_digest(case.native.printed),R,flush=True)
    weight = grid_weight(COLD_CELL)**R
    disconnected(reader,case,pins,weight)
    outputs = []
    for live,offset,sign in product((False,True),repeat=3):
        if live and not offset:
            continue
        data = source(nx.cubical_graph(),relay=True,offset=offset,live=live)
        observations,pair = physical(data,case,int(sign))
        assert "budget" in rejected(lambda: PlaneMatchingReference(reader,pins,observations,weight=weight,limit=0))
        if not offset and sign:
            assert "excluded" in rejected(lambda: AttainedReference(reader,pins,observations,weight=weight,limit=0))
            continue
        if live:
            assert "budget" in rejected(lambda: AttainedReference(reader,pins,observations,weight=weight,limit=0))
        reader4 = AttainedReference(reader,pins,observations,weight=weight,limit=int(live))
        bundles = received_bundles(reader.native,reader4.ref)
        counts,k = literal_sectors(reader4.ref,bundles,observations,pair)
        got = {sh.old:sh.mass() for sh in reader4.shores}
        expected = {x:counts[x,0]+counts[x,1] for x,y in counts}
        assert got == expected and reader4.fiber.lift_count==1<<k
        masses,ones,lifts = {
            (False,False,False):([45,81],90,4820),
            (False,True,False):([45],9,4805),
            (False,True,True):([81],81,4805),
            (True,True,False):([24,36],42,4835),
            (True,True,True):([21,45],48,4835),
        }[live,offset,sign]
        assert sorted(got.values())==masses and k==lifts and sum(c for (_,b),c in counts.items() if b)==ones
        assert reader4.fiber.logical_count * weight * (1<<1000) < 1
        assert all(sh.degree_rank==3 and sh.signed.rank==int(live) for sh in reader4.shores)
        assert all(eligible_graph(sh.graph).size()==sh.graph.size() for sh in reader4.shores)
        print("conditions",live,offset,sign,len(observations),pair,counts,k,got,flush=True)
        rng = Random(2285+int(sign))
        sample = reader4.draw_pair(pair,rng)
        assert len(sample)==2
        assert "disjoint" in rejected(lambda: reader4.draw_pair((pair[0],observations[0][0][0]),rng))
        if offset and not live:
            named = reader4.draw(rng)
            cost,word = reader.native.complete(named)
            combined = {abs(reader.native.mapping[v]):word[abs(reader.native.mapping[v])] for v in reader.native.sites}
            assert signed_price(reader,case,pins,observations,combined)==(cost,word)
            outputs.append(word)
    print("full words",checked_repeated_words(reader.native,reader.fibers.pinned,R,outputs),flush=True)


def matchings(graph,active):
    if not active:
        yield frozenset()
        return
    v = min(active)
    for u in set(graph[v])&active:
        for m in matchings(graph,active-{u,v}):
            yield m | {edge(u,v)}


def inventory():
    data = Counter()
    rng = Random(209821)
    punctured = nx.complete_bipartite_graph(3,3)
    punctured.add_edges_from([(0,6),(3,7)])
    # Two forced leaves leave only a square, even though the supplied support was nonplanar.
    assert not nx.check_planarity(punctured)[0]
    for graph in [punctured,nx.disjoint_union(nx.complete_graph(4),nx.cycle_graph(4)),
                  *(g for g in nx.graph_atlas_g() if len(g) <= 6 and not len(g)%2)]:
        valid = list(matchings(graph,set(graph)))
        if not valid:
            continue
        g = eligible_graph(graph)
        assert {edge(u,v) for u,v in g.edges} == set().union(*valid)
        if not nx.check_planarity(g)[0]:
            continue
        data['graphs'] += 1
        labels = {edge(u,v):rng.randrange(16) for u,v in g.edges}
        cells = {}
        for m in valid:
            y = 0
            for e in m:
                y ^= labels[e]
            cells.setdefault(y,set()).add(m)
        hull = attained(g,labels,4)
        affine = {next(iter(cells))}
        for y in cells:
            affine |= {x ^ y ^ hull.origin for x in affine}
        assert len(affine)==1<<len(hull.pivots) and hull.origin in cells
        for target in range(16):
            assert hull.contains(target)==(target in affine)
            if target not in affine:
                assert "outside" in rejected(lambda: projected_plane(g,labels,target,hull,4))
                data["outside"] += 1
                continue
            plane = projected_plane(g,labels,target,hull,4)
            k = plane.count(g,plane.target)
            got = set()
            for j in range(k):
                mate = plane.unrank(j)
                got.add(frozenset(edge(u,v) for u,v in mate.items()))
            assert len(got)==k and got==cells.get(target,set())
            data["matchings"] += k
            data["positive" if k else "holes"] += 1
    assert data['holes']>0
    print("all targets",data,flush=True)


def growing():
    for t in (4,12):
        base = nx.circular_ladder_graph(t)
        base.graph["nominations"] = {v:(v+t)%(2*t) for v in base}
        # The original ladder is small enough to count independently.
        actual = list(matchings(base,set(base)))
        for live in (False,True):
            data = source(base,live=live)
            _,law,old,_,_,_ = data
            for sign in range(1+live):
                rows = typed(data,sign)
                for x in (old,old^((1<<law.n)-1)):
                    model = AttainedShore(law,x,rows,limit=int(live))
                    assert model.degree_rank == t-1 and model.signed.rank == int(live)
                    assert model.graph.size()==6*t and nx.edge_connectivity(model.graph)==3
                    assert eligible_graph(model.graph).size()==model.graph.size()
                    assert "budget" in rejected(lambda: PlaneShore(law,x,rows,limit=int(live)))
                    assert "budget" in rejected(lambda: JoinedShore(law,x,rows,limit=int(live)))
                    if t==12:
                        assert "budget" in rejected(lambda: JoinedShore(law,x,rows))
                        assert "budget" in rejected(lambda: PlaneShore(law,x,rows))
                    if live:
                        selected = tuple(sorted(i for i,c in nx.bipartite.color(base).items() if not c))[:3]
                        marks = [edge(v,base.graph["nominations"][v]) for v in selected]
                        expect = sum((sum(e in m for e in marks)+1)%2 == sign for m in actual)
                    else:
                        expect = len(actual)
                    assert model.count == expect,(t,sign,expect,model.count)
                print("three-edge-connected",t,live,sign,len(model.graph),model.degree_rank,model.signed.rank,model.count,flush=True)


if __name__ == "__main__":
    inventory()
    growing()
    for layout in (False,True):
        physical_test(layout)
