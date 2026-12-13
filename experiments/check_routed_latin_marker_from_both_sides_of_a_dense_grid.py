"""Distant changes in both marker masses on the received two-route problem."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random
from types import SimpleNamespace

import networkx as nx

from affine_component_profiles_for_three_shore_sat_matchings import component_matching
from check_both_marker_sectors_in_shared_color_joins import ring
from linear_positive_triples_on_a_programmable_prism import Split, linear
from rainbow_matchings_in_the_compact_sat_source import projection
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from rotations_of_two_routed_colors_at_ranked_prism_joins import IndependentWeights, RoutedLatin
from shared_color_completions_at_the_prism_marker import SharedColorTable
from three_shore_sat_matching_by_independent_color_parities import parity_basis,ranked_matching


def routed(cells):
    """Each (u,v,tied) nominates the same rotation or two distinct rotations."""
    cycles = defaultdict(list)
    for i,(u,v,tied) in enumerate(cells):
        cycles[0,u].append(i)
        cycles[1,v].append(i)
    assert min(map(len,cycles.values()))>=2
    nxt = {}
    for (side,key),uses in cycles.items():
        for i,j in zip(uses,uses[1:]+uses[:1],strict=True):
            nxt[i,side] = j
    rows = []
    for i,(u,v,tied) in enumerate(cells):
        for a,b in product(range(3),repeat=2):
            dest = i
            if (a,b)==(0,1):
                dest = nxt[i,0]
            if (a,b)==((2,0) if tied else (0,2)):
                dest = nxt[i,1]
            rows.append((3*i+a,3*i+b,3*dest+(a+b)%3))
    return tuple(rows),cycles


def control(t=4,r=4,length=2,*,tied=True):
    """Centrally marked corridor with two possible splices outside it."""
    assert t>=2 and r>=1+int(tied) and length>=1
    cells = [(0,0,False)]*(2*length+1)
    cells += [(i+2,j+2,i==j) for i in range(t) for j in range(t)]
    cells += [(0,2,False),(2,0,False),(1,2,False),(2,1,False)]
    if tied:
        # No extra independent choices of flags. The weight is purely local.
        cells += [(1,2+t,True),(2+t,1,True)]*r
    else:
        for j in range(r):
            cells += [(1,2+t+j,False),(2+t+j,1,False)]*2
    cells = tuple(cells)
    p,cycles = routed(cells)
    q = list(p)
    swaps = {}
    for side in (0,1):
        # Swap the two outgoing arcs after the last block on each circuit.
        def end(k):
            block = cycles[side,k][-1]
            return 9*block+(1 if not side else 6 if cells[block][2] else 2)
        i,j = map(end,(0,1))
        q[i] = (*p[i][:2],p[j][2])
        q[j] = (*p[j][:2],p[i][2])
        swaps[i],swaps[j] = j,i
    mark = 9*length
    default = set()
    for i,(u,v,tied) in enumerate(cells):
        # Both main and auxiliary left circuits are active. All others are inactive.
        k = int(u in (0,1))
        default.update(9*i+3*a+(a+k)%3 for a in range(3))
    assert all((a in default)==(b in default) for a,b in swaps.items())
    assert mark not in default
    B,H,A = 1<<r,(t+1)<<(t-1),1<<(t-1)
    first = (2*H*(1+B)**2,H*(1+B)**2+A*B*B)
    second = (2*H*B,(H+A)*B*B)
    return SimpleNamespace(first=p,second=tuple(q),mark=mark,swaps=swaps,default=default,
                           expected=(first,second),cells=cells,parameters=(t,r,length),tied=tied)


def programs(job):
    q = len(job.first)//3
    rows = [[] for _ in range(3*q)]
    for i,triple in enumerate(job.first):
        for s,u in enumerate(triple):
            rows[q*s+u].append(i)
    for row in rows:
        row.sort(key=lambda e:(e not in job.default,e!=job.mark))
        assert len(row)==3 and sum(x in job.default for x in row)==1
    idx = job.first[job.mark][0]
    rows[0],rows[idx] = rows[idx],rows[0]
    out = []
    for flip,tr in enumerate((job.first,job.second)):
        def label(i,e):
            return 1+(job.swaps.get(e,e) if flip and i>=2*q else e)
        ordered = tuple(tuple(label(i,e) for e in row) for i,row in enumerate(rows))
        assert ordered[0][1]==1+job.mark and linear(ordered)
        assert all(all(tr[x-1][2]==i for x in row) for i,row in enumerate(ordered[2*q:]))
        a = Split(ordered,by_color=True)
        assert a.program.marker==4 and a.program.advances(3)
        assert a.decode(a.program.default)==sum(1<<j for j in job.default)
        out.append(a)
    assert sum(x!=y for x,y in zip(*(a.program.successor for a in out),strict=True))==8
    return tuple(out)


def row_distance(triples,mark,swaps):
    graph = nx.Graph()
    for e,tr in enumerate(triples):
        graph.add_edges_from((e,(s,u)) for s,u in enumerate(tr))
    assert nx.is_connected(graph)
    distances = nx.single_source_shortest_path_length(graph,mark)
    return min(distances[j] for j in swaps)


def priors(triples,marker):
    q = len(triples)//3
    ranks = []
    for first,second in combinations(range(3),2):
        rep,allowed = projection(triples,set(range(len(triples))),first,second)
        assert rep is not None and len(allowed)==len(triples)
        rows,feasible = parity_basis(triples,allowed,first,second)
        assert feasible
        ranks.append(len(rows))
        permuted = [(r[first],r[second],r[3-first-second]) for r in triples]
        graph = nx.Graph(((0,u),(1,v)) for u,v,_ in permuted)
        assert not nx.check_planarity(graph)[0]
        if second==1:
            assert all(len({w for a,b,w in permuted[9*i:9*i+9]})==5
                       for i in range(len(permuted)//9))
        else:
            assert nx.is_connected(graph) and graph.number_of_edges()>9
        try:
            RotationCover(permuted,marker)
        except ValueError:
            pass
        else:
            raise AssertionError("three exported colors already suffice")
    r = ranked_matching(q,triples)
    local = component_matching(q,triples)
    return ranks,r.status,local.status


def marked_replay(job,do_prior=True):
    t,r,length = job.parameters
    out = []
    for i,tr in enumerate((job.first,job.second)):
        engine = RoutedLatin(tr,job.mark)
        assert engine.verify(job.default)
        assert engine.counts()==job.expected[i]
        assert engine.circuits==2*(t+(1 if job.tied else r))+4-2*i
        assert len(engine.independent.weights)==t+(0 if job.tied else 2*r)+4-2*i
        distance = row_distance(tr,job.mark,job.swaps)
        assert distance>=2*length
        rng = Random(901+length+i)
        for j in (None,0,1):
            x = engine.draw(rng,bit=j)
            assert engine.verify(x)
            assert j is None or int(job.mark in x)==j
        odds = Fraction(engine.counts()[1],sum(engine.counts()))
        out.append(odds)
        prior = priors(tr,job.mark) if do_prior else ()
        if do_prior:
            n = len(job.cells)
            lost = 2*(r-1) if job.tied else 0
            assert prior==([3*n-1-lost,2*n-lost,2*n-lost],"rank cap","nonaffine or over cap")
        if job.tied:
            # Forget multiplicities only after exact profile compatibility.
            rank = len(engine.independent.weights)
            flat = IndependentWeights({j:(1,1) for j in range(rank)},engine.independent.edges)
            unweighted = sum(flat.run(pins) for pins,rot,_ in engine.options if job.mark in rot)
            naive = Fraction(unweighted,flat.run({}))
            if i and r>=4:
                assert naive==Fraction(t+1,3*t+1)
                assert odds-naive>Fraction(1,4)
        print("parameters, switched, cells, distance, circuits, probability, prior",
              job.parameters,i,len(job.cells),distance,engine.circuits,odds,prior,flush=True)
    if t>=4 and r>=4:
        assert out[1]-out[0]>Fraction(1,2)+Fraction(1,512)


def all_graphs():
    rng = Random(198012)
    passed = refused = 0
    for n in range(1,6):
        pairs = tuple(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            edges = [e for j,e in enumerate(pairs) if mask>>j&1]
            weights = {u:(1+rng.randrange(7),rng.randrange(5)) for u in range(n)}
            try:
                solver = IndependentWeights(weights,edges)
            except ValueError as exc:
                assert "no pendant or twin" in str(exc)
                refused += 1
                continue
            for pins in ({},{0:0},{0:1}):
                total = 0
                for row in product((0,1),repeat=n):
                    if any(row[i]!=v for i,v in pins.items()) or any(
                            row[a] and row[b] for a,b in edges):
                        continue
                    amount = 1
                    for j,bit in enumerate(row):
                        amount *= weights[j][bit]
                    total += amount
                assert solver.run(pins)==total
                if total:
                    word = solver.run(pins,rng=rng)
                    assert all(word[i]==v for i,v in pins.items())
                    assert not any(word[a] and word[b] for a,b in edges)
                    assert all(weights[i][word[i]] for i in word)
                passed += 1
    assert refused
    print("pinned weighted independent counts, graph refusals",passed,refused)


def all_rotations():
    rng = Random(71717)
    checked = empty = 0
    for code in product((False,True),repeat=4):
        rows,_ = routed([(u,v,tied) for (u,v),tied in zip(
                         product(range(2),repeat=2),code,strict=True)])
        # Inspect all 6^4 projected assignments without using any routed labels.
        eligible = []
        configs = [tuple(tuple(9*i+3*j+p[j] for j in range(3))
                         for p in permutations(range(3))) for i in range(4)]
        for mats in product(*configs):
            selection = sum(mats,())
            if len({rows[e][2] for e in selection})==12:
                eligible.append(set(selection))
        rename = [rng.sample(range(12),12) for _ in range(3)]
        order = rng.sample(range(36),36)
        relabelled = tuple(tuple((j,rename[j][v]) for j,v in enumerate(rows[e])) for e in order)
        for mark in range(36):
            rule = RoutedLatin(relabelled,mark)
            goal = tuple(sum((order[mark] in s)==bit for s in eligible) for bit in (0,1))
            assert rule.counts()==goal
            for bit in (0,1):
                if goal[bit]:
                    result = rule.draw(rng,bit=bit)
                    assert rule.verify(result) and {order[e] for e in result} in eligible
                    assert (mark in result)==bit
                else:
                    empty += 1
                    try:
                        rule.draw(rng,bit=bit)
                    except ValueError:
                        pass
                    else:
                        raise AssertionError("accepted an empty marker branch")
                checked += 1
        assert SharedColorTable(rows,1).counts()==RoutedLatin(rows,1).counts()
    assert empty
    for m in (2,4,8,256):
        a = RoutedLatin(ring(m),1)
        assert a.circuits==1 and a.counts()==(1<<m,1) and a.verify(a.draw(rng))
    print("permuted labelled sectors, empty",checked,empty)


if __name__=="__main__":
    all_graphs()
    all_rotations()
    for t in (2,4,6,10,14):
        for tied in (False,True):
            j = control(t,4,t,tied=tied)
            marked_replay(j)
            programs(j)
