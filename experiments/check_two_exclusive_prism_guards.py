"""Exercise common normalization, the actual measured pair, and an uncovered arm."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import prod
from random import Random
from sys import argv

import numpy as np
import networkx as nx

from check_two_remote_unit_sites_on_measured_prism_bundles import (
    Arms,fixture,restored,carrier,model,program,
)
from reading_a_pair_behind_two_exclusive_prism_guards import (
    ReceivedJoin,RotationFactors,active_graph,estimate,interval,orient,HEIGHT,twins,
)
from two_remote_switches_at_a_numbered_prism_pair import Shape


def signed(inv,large):
    arms = Arms(12,adjacent=True)
    p,table = fixture(arms,inv)
    assert table[3]==(0,0)
    if large:
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.program==p and rec.unit==job.ground_factor
        print("bundles,pairs,tap",rec.law.N,len(obs),tap)
    else:
        rec = model(p)
    assert rec.inverted==inv
    f,(u,v,x,y),counts = restored(rec,arms,table)
    assert counts==(294766534,4365914851)
    if large:
        assert F(*rec.floor_counts(counts))==F(*counts)**(-1 if inv else 1)
    try:
        twins(rec)
    except ValueError as ex:
        assert "twin neighborhoods" in str(ex)
    else:
        raise AssertionError("opposite private groups passed as twins")
    coin,h,steps = estimate(rec)
    target = F(counts[1-inv],sum(counts))
    assert abs(coin.probability()-target)<=coin.error<F(1,4)
    rng = Random(83209)
    hist = Counter(coin.draw(rng) for _ in range(4096))
    assert len(hist)==4
    print("h,calls,target,return,error,samples",h,steps,float(target),
          float(coin.probability()),float(coin.error),hist)
    if not large:
        return
    for sector,bit in product((0,1,2),(0,1)):
        active = {j for j,i in ((u,sector==1),(v,sector==2),(x,bit)) if i}
        picks = [e for ids,tbl in f.tables for e in
                 rng.choice(tbl[tuple(int(i in active) for i in ids)])]
        word = rec.lift(picks,rng)
        n = rec.law.N
        bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
        names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
        assert all(names[i-1]^names[j-1]==value for (i,j),value in obs)
        spins = names.reshape(n,30).sum(axis=1)%2
        spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
        assert rec.law.energy(spin)==rec.law.floor
        pair = tuple(int(names[j-1]) for j in tap)
        assert pair[0]^pair[1]==(1-bit)^inv
        print("actual sector,mark,tap",sector,1-bit,pair)


def compare():
    # Work with the same rounded terminal responses as the switch control.
    options = tuple(combinations_with_replacement(range(4),5))
    def terminal(t):
        plan,(v,o) = Shape(Arms(12)).plan()
        S = 1<<90
        r = [int(S*t)]
        for half,kids in plan:
            r.append(S**(len(kids)+1)//((1+half)*prod(S+r[k] for k in kids)))
        W = F(r[plan[v-1][1][0]],S)
        E = F(r[o+1],S)
        price = (1+F(r[o],S))**-1
        activity = {mask:(1+W)**-3*(1+E)**-(2-mask.bit_count()) for mask in range(4)}
        return ({x:tuple(prod(1 if mask&sector else 1+activity[mask] for mask in x)
                         for sector in (0,1,2)) for x in options},price)

    small,big = terminal(F(65,1000)),terminal(F(73,100))
    def marker(src,x,y,a,b):
        rows,q = src
        mass = (1,q**a,q**b)
        v = sum(h*j*rate for h,j,rate in zip(rows[x],rows[y],mass))
        f = sum((h+j)*rate for h,j,rate in zip(rows[x],rows[y],mass))
        return v/(v+f)
    def gap(x,y,a=12,b=12):
        return marker(small,x,y,a,b)-marker(big,x,y,a,b)
    for x,y in (((1,)*5,(2,)*5),((1,1,2,2,2),(0,)*5)):
        g = gap(x,y)
        r = gap(x,y,12,7)
        assert 0<r<g<F(486223,10**6)
        print("arms and changes for 12/12 and 12/7",x,y,float(g),float(r))
    largest,x,y = max((gap(x,y),x,y) for x,y in product(options,repeat=2))
    print("rounded cases,worst",len(options)**2,x,y,float(largest))
    assert F(49005,100000)<largest<F(49006,100000)


def all_shapes():
    rng = Random(32592)
    k = 0
    for a,b,c,d in product(range(6),repeat=4):
        if not (b<=a and c<=a and d<=b):
            continue
        for e in range(1+min(c,d)):
            edges = [(0,1),(2,3)]
            arm = list(range(10,10+a+b-e))
            left = arm[:a]
            right = left[:e]+arm[a:]
            for x,group,shared in ((0,left,c),(1,right,d)):
                edges.extend((s,v) for s in (x,x+2) for v in group)
                edges.extend((3-x,v) for v in group[:shared])
            edges.extend([(2,4),(3,5),(4,6),(5,7),(6,7),(6,8),(8,9)])
            edges.extend((i,8+rng.randrange(2)) for i in arm)
            edges.extend((r,4+rng.randrange(4)) for r in rng.sample(arm,min(3,len(arm))))
            # The high units have six common discounted guards outside the arms.
            edges.extend((j,i) for j in (2,3) for i in range(30,36))
            graph = {v:set() for v in [*range(10),*arm,*range(30,36)]}
            for v,u in edges:
                graph[v].add(u)
                graph[u].add(v)
            w = {v:(F(1,2) if v>=30 or v in (8,9) else F(1)) for v in graph}
            assert all(w[v]<1 or v in (2,3) or len(ns)<=6 for v,ns in graph.items())
            orient(w,graph,(0,1))
            by = [0,0]
            for mask in range(1024):
                chosen = {j for j in range(10) if mask>>j & 1}
                if any(chosen&graph[j] for j in chosen):
                    continue
                n = sum(not (graph[j]&chosen) for j in arm)
                by[int(mask&3==0)] += ((2 if mask&12 else 3)**6
                    <<(n+2-(mask>>8).bit_count()))
            p = F(by[1],sum(by))
            for h in (0,2,HEIGHT):
                (l,r),_ = interval(w,graph,(0,1),(2,3),h)
                assert l<=p<=r
            assert r-l<F(499,1000)
            k += 1
    assert k==504
    print("covered shapes",k)


def uncovered():
    # Both exceptions see six 1/16 sites and one another.
    # The first discounted site also meets an outside neighbor of x and y.
    cells = [(0,1),(2,3),(4,9)]
    cells += [(r,j) for r in (0,1) for j in range(4,9)]
    cells += [(r,j) for r in (2,3) for j in range(9,15)]
    cells += [(j,) for j in range(9,15) for _ in range(4)]
    for inv in (False,True):
        rec = model(program(cells,inv))
        f = RotationFactors(rec.triples,rec.marker)
        w,a = active_graph(f)
        assert len(a)==15 and f.scalar==1 and list(w.values()).count(F(1,16))==6
        ports = f.tables[f.at][0]
        old = nx.Graph(a_edges(cells))
        new = nx.Graph(a)
        nx.set_node_attributes(old,{v:(v<=1,v>=9) for v in old},"role")
        nx.set_node_attributes(new,{v:(v in ports,w[v]<1) for v in new},"role")
        assert nx.is_isomorphic(old,new,node_match=lambda u,v:u==v)
        try:
            orient(w,a,ports)
        except ValueError as ex:
            assert "no opposite cover" in str(ex)
        else:
            raise AssertionError("uncovered contacts")
        # Both roots absent. Partition by hub states and joint arm vacancy.
        by = [[0,0],[0,0]]
        for mask in range(1<<15):
            if any(mask>>v&mask>>u&1 for v,u in a_edges(cells)):
                continue
            price = 1<<(4*(6-(mask>>9).bit_count()))
            by[int(bool(mask&12))][int(mask&3==0)] += price
        assert by[0]==[2*17**6,16*33*17**5]
        assert by[1]==[4*16**6,64*16**6]
        absent,active = by[0][1],by[1][1]//2
        X = F(by[0][0]//2+by[1][0]//4,absent+active)
        s = F(active,absent+2*active)
        truth = F(absent+2*active,sum(map(sum,by)))
        mistaken = 1/(1+2*(X+(1-X)*s))
        assert (3+X)*s+2*s>1+X and truth-mistaken>F(1,4)
        print("uncovered,sign,XOR,incorrect substitution",inv,
              float(1-truth if inv else truth),float(1-mistaken if inv else mistaken))


def a_edges(cells):
    return (cell for cell in cells if len(cell)==2)


if __name__=="__main__":
    if "bundles" not in argv:
        all_shapes()
        uncovered()
        compare()
    for inv in (False,True):
        signed(inv,"bundles" in argv)
