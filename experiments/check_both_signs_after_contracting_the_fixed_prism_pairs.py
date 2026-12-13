"""Independent right-shore census, graph projection and guard checks for homogeneous exchanges."""
from collections import Counter
from dataclasses import replace
from itertools import product
from random import Random

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import (
    E,GRID,bipartite,MODES,bitset)
from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import (
    BRIDGE,PairedGraph,equality,compact,guard)
from independent_sets_on_paired_rotation_contacts import PairedRotations
from rotation_covers_for_exchanged_latin_prism_colors import RotationCover
from seeded_exact_one_ports import solutions
from three_positive_uses_for_a_guarded_prism_marker import valid

BOUNDARY = tuple(product(range(2),repeat=3))


def table(net):
    c = Counter(k for k,w in net.states())
    return tuple(c[k] for k in BOUNDARY)


def right_only(net):
    """Choose at each E vertex which incident edge covers it. Check every T independently."""
    options = [i for i,t in enumerate(net.types) if t==E]
    left = set(range(len(net.types)))-set(options)
    near = {}
    for p,q in net.links:
        assert (p[0] in left)!=(q[0] in left)
        near[p],near[q] = q,p
    assert all(i in left for i,k in net.ends)
    where = {p:i for i,p in enumerate(net.ends)}
    fixed = [i for i in left if i not in {v for v,k in net.ends}]
    flexible = sorted(left-set(fixed))
    tally = Counter()
    for choice in product(range(3),repeat=len(options)):
        active = {near[i,k] for i,k in zip(options,choice)}
        def mask(v):
            return sum(1<<j for j in range(3) if (v,j) in active)
        if any(mask(i) not in MODES[net.types[i]] for i in fixed):
            continue
        kept = {v:mask(v) for v in flexible}
        for word in BOUNDARY:
            taken = kept.copy()
            for (v,j),k in where.items():
                taken[v] |= word[k]<<j
            if all(m in MODES[net.types[i]] for i,m in taken.items()):
                tally[word] += 1
    return tuple(tally[w] for w in BOUNDARY)


def signature():
    first = bipartite((1,2,2,1,1),(E,)*4,GRID)
    for n,want in ((first,(3,3,1,1,1,0,1,0)),(equality(first),(10,2,1,1,4,1,3,3)),
                   (BRIDGE,(12,0,0,0,0,0,0,0)),(equality(),(12,0,0,0,0,0,0,12))):
        assert table(n)==want==right_only(n)
        print("tied, regular, boundary",len(n.types)-n.types.count(E),n.types.count(E),want)
    for tags in product(range(3),repeat=5):
        old = replace(first,types=tags+(E,)*4)
        p = table(old)
        assert not (p[0] and sum(p)==p[0])
        for v in (p,table(equality(old))):
            assert not (v[0] and v[7] and sum(v)==v[0]+v[7])
    print("all 243 homogeneous replacements on the five-left pattern failed")


def read(triples,mark,seed):
    indices = list(range(len(triples)))
    Random(seed).shuffle(indices)
    t = [tuple((k,x*13+5) for k,x in enumerate(triples[i])) for i in indices]
    for f in [PairedRotations,RotationCover]:
        try:
            f(t,indices.index(mark))
        except ValueError as e:
            assert str(e) in ("expected exactly two nominated rotations","too many exceptional cells")
        else:
            raise AssertionError("old branch promise accepted this host")
    return PairedGraph(t,indices.index(mark))


def slots(h):
    """Read all labelled pairs and singleton endpoints in the original cell numbering."""
    graph = PairedGraph(h.triples,1)
    old = {}
    for v,s in enumerate(graph.cells):
        k, = {e//9 for o in s for e in o.labels}
        old[v] = k
    return ({old[i]:frozenset((old[x],old[y])) for i,(x,y) in graph.pairs.items()},
            {old[i]:old[y] for i,y in graph.single.items()})


def covered(first,second):
    assert first.net.types==second.net.types and first.base==second.base
    x,u = slots(first)
    y,v = slots(second)
    assert x==y
    diff = {i for i in u if u[i]!=v[i]}
    n = len(first.perm)
    assert diff=={n+i for i,(p,q) in enumerate(zip(first.perm,second.perm)) if p!=q}
    moved = [i for i,(p,q) in enumerate(zip(first.triples,second.triples)) if p!=q]
    assert len(moved)==2*len(diff)
    for sign in (True,False):
        a,b = (h.program(0,sign).program for h in (first,second))
        assert a.default==b.default and a.advances(3) and b.advances(3)
        shifted = sum(s!=t for s,t in zip(a.successor,b.successor))
        assert shifted==2*len(moved)
    print("singleton changes, altered labels, successors",len(diff),len(moved),shifted)
    return len(diff)


def verify_compact():
    yes,no = compact(True),compact(False)
    assert covered(yes,no)==4
    for h,want in [(yes,(1728,3456)),(no,(1728,0))]:
        g = read(h.triples,1,294)
        assert Counter(map(len,nx.connected_components(g.graph)))=={1:6,8:3}
        actual = Counter()
        triple = [1]+[9*9+i for i in (0,1,2)]
        for pattern in product(range(2),repeat=3):
            if any(sum(pattern[x] for x in row)!=1 for row in h.rows):
                continue
            a = {i for i,x in enumerate(pattern) if x}
            for k in range(h.radix):
                selected = h.selection(a,k)
                assert h.decode(selected)==a
                actual.update(selected & set(triple))
        assert g.counts()==want==(sum(want)-actual[1],actual[1])
        for label in triple[1:]:
            assert read(h.triples,label,813).counts()==(sum(want)-actual[label],actual[label])
        complement = read(h.triples,0,131)
        assert complement.counts()==want[::-1]
        # Each selected double edge blocks one of the three singleton candidates.
        masses = Counter(sum(g.weight(m)) for m in g.viable())
        candidates = list(g.candidates())
        print("tiny",want,"surviving matchings and weights",masses,"candidates",len(candidates))
        assert len(candidates)==6**3==len(set(map(frozenset,candidates)))
        assert set(masses)=={6**3}
        assert sum(masses.values())*6**3==sum(want)
        # Direct enumeration only at the three occurrence flags, allowing repeated rows.
        assert len([a for a in product(range(2),repeat=3)
                    if all(sum(a[x] for x in row)==1 for row in h.rows)])==sum(want)//h.radix


def test_guard(cnf,expected):
    init,h = guard(1,cnf,1)
    assert h.r==81 and len(h.net.types)==1620
    assert h.rows[0][1]==init.program.marker-1
    c = read(h.triples,10,1331)
    assert Counter(map(len,nx.connected_components(c.graph)))=={1:2*h.r,8:h.r}
    original = init.source.old
    counts = Counter()
    seen = set()
    a,b = h.program(1,False),h.program(1,True)
    assert a.program.successor==b.program.successor and a.program.default==b.program.default
    for active in solutions(h.rows):
        val = init.decode(bitset(active))
        assert val not in seen and valid(original,val)
        seen.add(val)
        marker = val>>(original.marker-1)&1
        for rank in (0,h.radix-1):
            labels = h.selection(active,rank)
            assert h.decode(labels)==active
            assert int(10 in labels)==marker==int(9 not in labels)
            assert int(a.rows[0][1]-1 in labels)==marker
            assert int(b.rows[0][0]-1 in labels)==1-marker
        counts[marker]+=h.radix
    assert seen=={word for word in range(1<<original.variables) if valid(original,word)}
    assert (counts[0],counts[1])==(h.radix,h.radix*expected)
    print("guard",h.r,"cells",len(h.net.types),"permutation",a.program.m,"common 12^r",expected)
    return h


if __name__=="__main__":
    signature()
    verify_compact()
    a = test_guard(((1,-1),),4)
    b = test_guard(((1,),(-1,)),0)
    assert covered(a,b)>0
