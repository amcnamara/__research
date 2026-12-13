"""Observe two hubs from the signed bundles, without a graph on input."""
from fractions import Fraction as F
from itertools import product
from random import Random
from sys import argv

import networkx as nx
import numpy as np

from check_measured_unit_pairs_behind_a_remote_prism_exception import (
    ReceivedJoin,RotationFactors,active_graph,marker_bounds,carrier,model,estimate as remote,
    spaced,stopped,at_root,limited,RoutedLatin,
)
from two_remote_switches_at_a_numbered_prism_pair import Arms,program


def fixture(arms,inv):
    cut = 14+arms.switches
    # Three common half sites in addition to the two banks. They leave
    # either all ten contacts available or none of them available.
    cells = arms.core()+tuple((j,k) for j in range(4,14) for k in range(cut,cut+3))
    cells += tuple((k,) for k in range(14,cut+3))
    by = [[0,0] for _ in range(4)]
    for available,factor in [(1,8*1024),(0,19)]:
        for row,(x,y) in zip(by,arms.table(F(available),F(1,2)),strict=True):
            row[0] += x*factor*3**arms.switches
            row[1] += y*factor*3**arms.switches
    assert all(t.denominator==1 for row in by for t in row)
    return program(cells,inv),tuple(tuple(map(int,row)) for row in by)


def restored(rec,arms,expected):
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    x,y = f.tables[f.at][0]
    hubs = [v for v in w if w[v]==1 and len(a[v])>6]
    assert len(hubs)==2 and all(len(a[i])==6 and w[i]==1 for i in (x,y))
    assert all(set(a[v]).isdisjoint((x,y)) for v in hubs)
    u,v = hubs
    assert (v in a[u])==arms.adjacent
    contacts = (set(a[x])|set(a[y]))-{x,y}
    assert len(contacts)==10 and all(w[i]==1 for i in contacts)
    both = (set(a[u])&set(a[v]))-{u,v}
    assert len(contacts&both)==10*arms.twins and len(both-contacts)==arms.overlap
    for z in hubs:
        assert sum(w[i]<1 for i in a[z])==arms.count
    assert all(w[i] in (1,F(1,2)) for i in w) and f.scalar==1
    assert len(f.edges)==sum(map(len,a.values()))//2
    assert sorted(f.weights.values())==[(1,1)]*14+[(2,1)]*(arms.switches+3)
    g = nx.Graph(a)
    # Independent contraction of the actual adjacency. Condition on the
    # two hubs, two roots and three high-degree half sites. All other
    # occupation choices now factor even when two blockers meet them.
    fixed = [u,v,x,y]+[i for i in w if w[i]<1 and len(a[i])==10]
    free = set(w)-set(fixed)
    assert len(fixed)==7 and not g.subgraph(free).number_of_edges()
    table = [[0,0] for _ in range(4)]
    for bits in product(range(2),repeat=7):
        active = {i for i,b in zip(fixed,bits) if b}
        if g.subgraph(active).number_of_edges():
            continue
        price = 1
        for i in w:
            zero,one = f.weights[i]
            if i in free:
                price *= zero if active.intersection(a[i]) else zero+one
            else:
                price *= (zero,one)[int(i in active)]
        table[bits[0]+2*bits[1]][int(not (bits[2] or bits[3]))] += price
    assert tuple(map(tuple,table))==expected
    counts = tuple(map(sum,zip(*table)))
    truth = F(counts[1-rec.inverted],sum(counts))
    b = marker_bounds(rec.triples,rec.marker)
    miss = abs(b.coin(rec).probability()-truth)
    if not arms.twins:
        assert miss>F(1,4)
        for method,err in [(spaced,"too close"),(stopped,"unpaid"),
                           (at_root,"cap"),(limited,"exception"),(remote,"remote"),
                           (lambda r:RoutedLatin(r.triples,r.marker),"pendant")]:
            try:
                method(rec)
            except ValueError as ex:
                assert err in str(ex),ex
            else:
                raise AssertionError(str(method))
    print("cells,sign,counts,XOR,miss",b.cells,int(rec.inverted),counts,truth,float(miss))
    return f,(u,v,x,y),counts


def bundles():
    arms = Arms(12)
    for inv in (False,True):
        p,table = fixture(arms,inv)
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.inverted==inv and rec.program==p and rec.unit==job.ground_factor
        f,(u,v,x,y),counts = restored(rec,arms,table)
        assert F(*rec.floor_counts(counts))==F(*counts)**(-1 if inv else 1)
        n = rec.law.N
        print("bundles,pairs,tap,table",n,len(obs),tap,table)
        rng = Random(190307)
        for b,c,t in product(range(2),repeat=3):
            active = {j for j,i in ((u,b),(v,c),(x,t)) if i}
            picks = [e for ids,tbl in f.tables for e in
                     rng.choice(tbl[tuple(int(i in active) for i in ids)])]
            word = rec.lift(picks,rng)
            bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
            assert all(names[i-1]^names[j-1]==a for (i,j),a in obs)
            spins = names.reshape(n,30).sum(axis=1)%2
            spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
            assert rec.law.energy(spin)==rec.law.floor
            pair = tuple(int(names[j-1]) for j in tap)
            assert pair[0]^pair[1]==(1-t)^inv
            print("sector,mark,tap",b+2*c,1-t,pair)
        del job,reader,rec


def check():
    for arms in (Arms(0),Arms(6),Arms(12),Arms(12,adjacent=True),
                 Arms(12,twins=True),Arms(12,twins=True,adjacent=True)):
        for inv in (False,True):
            p,table = fixture(arms,inv)
            restored(model(p),arms,table)
        print(arms,table)


if __name__=="__main__":
    if "bundles" in argv:
        bundles()
    else:
        check()
