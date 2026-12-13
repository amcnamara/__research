"""Compare all ports with matrix constraints, closed addresses and the exact guarded words."""
from collections import Counter,defaultdict
from itertools import product
from random import Random

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import (
    MixedGuard,bitset,probe,ZERO,COPY,DELAY,MODES,E,split,extend,selected,Network)
from independent_sets_on_paired_rotation_contacts import PairedRotations
from rotation_covers_for_exchanged_latin_prism_colors import recover,RotationCover
from seeded_exact_one_ports import solutions
from three_positive_uses_for_a_guarded_prism_marker import valid


def boundary(net):
    """Independently enumerate masks without the pruning order in Network.states."""
    pairs = net.links
    assert set(net.graph())==set(range(len(net.types)))
    result = Counter()
    for w in product(*(MODES[t] for t in net.types)):
        if all((w[i]>>a&1)==(w[j]>>b&1) for (i,a),(j,b) in pairs):
            result[tuple(w[i]>>a&1 for i,a in net.ends)] += 1
    return result


def check_parts():
    for net,expected in [(ZERO,{(0,0,0):1}),(DELAY,{(0,0):4,(1,1):2}),
                         (COPY,{(0,0,0):1,(1,1,1):1})]:
        answer = Counter(k for k,w in net.states())
        assert answer==expected
        if net!=COPY:
            assert boundary(net)==expected
        print("open",len(net.types),[answer[k] for k in product(range(2),repeat=len(net.ends))])
    ties = lambda w:sum(bool(w[i]>>a&1) for (i,a),_ in COPY.links)
    assert all(ties(w)==8 for k,w in COPY.states())
    # A tempting cross-connection tying the last two columns is insufficient.
    off = list(COPY.links)
    found = False
    for i,j in product(range(len(off)),repeat=2):
        (a,b),(c,d) = off[i],off[j]
        if i>=j or a[0]<6 or c[0]<6:
            continue
        wrong = off.copy()
        wrong[i],wrong[j] = (a,d),(c,b)
        net = Network(COPY.types,tuple(wrong),COPY.ends)
        if len({(p[0],q[0]) for p,q in wrong})!=len(wrong):
            continue
        try:
            net.graph()
        except AssertionError:
            continue
        answers = Counter(k for k,w in net.states())
        if any(0<sum(k)<3 for k in answers):
            print("leaking reciprocal switch",i,j,[answers[k] for k in product(range(2),repeat=3)])
            found = True
            break
    assert found


def read(triples,seed):
    rng = Random(seed)
    idx = list(range(len(triples)))
    rng.shuffle(idx)
    received = [tuple((j,41*v+32) for j,v in enumerate(triples[e])) for e in idx]
    cells,ports = recover(received)
    graph = nx.Graph(list(ports.values()))
    assert graph.size()==len(ports) and nx.is_bipartite(graph) and nx.is_connected(graph)
    types = Counter(tuple(sorted(len(r.wires) for r in cell)) for cell in cells)
    assert set(types)=={(0,1,2),(1,1,1)}
    for f in (RotationCover,PairedRotations):
        try:
            f(received,idx.index(1))
        except ValueError as e:
            assert str(e) in ("too many exceptional cells","expected exactly two nominated rotations")
        else:
            raise AssertionError("old reader accepted the full mixed class")
    return types[(0,1,2)]


def literal(triples):
    rows = defaultdict(list)
    for i,t in enumerate(triples):
        for j,x in enumerate(t):
            rows[j,x].append(i)
    return set(solutions(tuple(rows.values())))


def tiny(enabled,inverted=False):
    net = probe(enabled)
    modes = [w for k,w in net.states()]
    default, = [w for w in modes if w[0]==2]
    triples,labels = net.emit(default)
    assert read(triples,17317)==18-int(not enabled)
    answer = {frozenset(selected(labels,w)) for w in modes}
    assert len(modes)==len(answer) and literal(triples)==answer
    compiled = split(triples,labels,default,inverted)
    lifts = []
    for s in sorted(answer,key=bitset):
        y = compiled.lift(bitset(s))
        assert compiled.decode(y)==bitset(s)
        x = int(1 in s)
        assert (y>>(compiled.program.marker-1)&1)^inverted==x
        lifts.append((x,y))
    assert Counter(x for x,y in lifts)==({0:1,1:2} if enabled else {0:1})
    return compiled.program,lifts,triples


def close():
    for inverted in (False,True):
        yes,wy,t = tiny(True,inverted)
        no,wn,u = tiny(False,inverted)
        assert sum(a!=b for a,b in zip(t,u))==2
        diff = [j for j,(a,b) in enumerate(zip(yes.successor,no.successor)) if a!=b]
        assert len(diff)==4
        assert yes.default==no.default==wn[0][1] and wn[0] in wy
        print("24 cells",inverted,"changed",diff,"counts",[len(wn),len(wy)-1])
    return True


def test_guard(cnf,expected):
    g = MixedGuard(1,cnf,1)
    assert read(g.triples,75632)==11*g.m
    old = g.source.source.old
    graph = g.network.graph()
    assert g.m==81 and len(graph)==16*g.m and graph.size()==24*g.m
    assert g.marker==g.rows[0][1] and g.physical.program.m==144*g.m
    sector,words = Counter(),set()
    for a in solutions(g.rows):
        assert 3*len(a)==g.m
        label,word = g.lift(a)
        b = int(g.marker in a)
        body = g.decode(word)
        assert valid(old,body)
        assert b==(label>>1&1)==(word>>3&1)==(body>>(old.marker-1)&1)
        assert body not in words
        words.add(body)
        sector[b] += 1
        state = g.modes(a)
        assert sum((state[i]>>j)&1 for (i,j),_ in g.network.links)==9*g.m
    assert words=={v for v in range(1<<old.variables) if valid(old,v)}
    assert [sector[0],sector[1]]==[1,expected]
    print("guard",len(graph),"ties",11*g.m,"three-cycle rows",g.physical.program.m,"counts",sector)
    return g.physical.program


def stretched():
    # On this particular 24-cell probe one extra length on a default-only wire
    # compensates the lowest number of inactive wires in the two marked choices.
    net = probe(True)
    ws = sorted([w for _,w in net.states()],key=lambda w:-w[0])
    counts = [sum(w[i]>>k&1 for (i,k),_ in net.links) for w in ws]
    assert counts==[11,12,13]
    for t in (1,3):
        lengths = [t]*36
        i = net.links.index(((0,1),(4,2)))
        lengths[i] += t
        h,lift,bits = extend(net,lengths)
        assert [bits(w) for w in ws]==[62*t,62*t,61*t]
        graph = h.graph()
        ties = [i for i,c in enumerate(h.types) if c!=E]
        distance = min(nx.shortest_path_length(graph,u,v) for u in ties for v in ties if u!=v)
        assert distance==4*t+1
        d = lift(ws[0])
        triples,rows = h.emit(d)
        assert read(triples,932)==len(ties)
        comp = split(triples,rows,d)
        for w in ws:
            for z in (0,(1<<bits(w))-1):
                labels = selected(rows,lift(w,z))
                assert int(1 in labels)==(w[0]==1)
                val = bitset(labels)
                assert comp.decode(comp.lift(val))==val
        print("stretched",len(graph),"distance",distance,"bits",[bits(w) for w in ws])


if __name__=="__main__":
    check_parts()
    assert close()
    stretched()
    yes = test_guard(((1,-1),),4)
    no = test_guard(((1,),(-1,)),0)
    assert yes.successor!=no.successor and yes.default==no.default
