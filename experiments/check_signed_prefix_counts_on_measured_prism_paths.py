"""Independent counts and label replays for exact prism path elimination."""
from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random

import networkx as nx

from check_crossing_path_prices_at_the_prism_marker import direct, fixture, power, tap
from exact_counts_from_competing_prism_path_bounds import ExactPaths, forest_count, mass
from permuted_singletons_on_cycles_of_paired_prism_contacts import CycleContacts
from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler


def signed():
    rng = Random(43320)
    stats = Counter()
    totals = Counter()
    for trial in range(1600):
        n = rng.randrange(1,6)
        w = [[rng.randint(-3,3) for _ in range(rng.randrange(1,6))] for _ in range(n)]
        if trial%5==0:
            for row in w:
                row[rng.randrange(len(row))] *= 1<<170
        def side():
            k = rng.randrange(n)
            table = sorted((rng.randrange(-2,3) for _ in w[k]),reverse=rng.choice((True,False)))
            return k,table
        edges = [(side(),side()) for _ in range(rng.randrange(2*n+2))]
        if edges:
            edges += [edges[0]]
        want = sum(prod(v[a] for v,a in zip(w,x))
                   for x in product(*(range(len(v)) for v in w))
                   if all(f[x[i]]<=g[x[j]] for (i,f),(j,g) in edges))
        actual = mass(w,edges,stats)
        assert actual==want
        totals[(actual>0)-(actual<0)] += 1
    assert mass([],[])==1 and all(totals[i] for i in (-1,0,1))
    assert stats['differences'] and stats['diagonal'] and min(stats['max lower'],stats['max upper'])>=2
    try:
        mass([[2]*3],[((0,[0,2,1]),(0,[1,1,1]))])
    except ValueError:
        pass
    else:
        raise AssertionError("nonmonotone input")
    print("signed unary totals",totals,stats)


def ranked():
    for t in (1,4):
        h,legs,_ = fixture(t)
        rng = Random(483)
        order = list(range(len(h.triples)))
        rng.shuffle(order)
        source = [h.triples[i] for i in order]
        target = {tuple(i for i,k in enumerate(order) if k in set(labels))
                  for labels in (h.selection(x) for x in direct(h))}
        checked = 0
        for m in range(len(source)):
            s = ExactPaths(source,m)
            assert s.counts==tuple(sum((m in y)==b for y in target) for b in (0,1))
            for b,z in enumerate(s.counts):
                expected = {y for y in target if (m in y)==b}
                assert {s.unrank(r,bit=b) for r in range(z)}==expected
                checked += z
                try:
                    s.unrank(z,bit=b)
                except IndexError:
                    pass
                else:
                    raise AssertionError("rank outside interval")
        print("all labels, all ranks",len(source),checked)


def crossing_orders(d,t,seed,leaves=0):
    # Two paths per pair of broken triangles. All path pairs now meet.
    assert d%2==0 and d>=2
    sigma = []
    legs = []
    for _ in range(d//2):
        j = len(sigma)
        sigma.extend((j+4,None,j+3,j+1,None,j))
        legs.extend((([],j+1,j+5),([],j+4,j+2)))
    def cross(left,right):
        n = len(sigma)
        sigma.extend((n,None,None))
        left.append(n+1)
        right.append(n+2)
    for a,b in combinations(legs,2):
        for _ in range(t):
            cross(a[0],b[0])
    rng = Random(seed)
    for row,_,_ in legs:
        rng.shuffle(row)
    if leaves:
        root = []
        cross(legs[0][0],root)
        for _ in range(leaves):
            leaf = []
            cross(root,leaf)
            cross(root,leaf)
            for u,v in zip(leaf,leaf[1:]+leaf[:1]):
                sigma[u] = 3*(v//3)+3-v%3
        for u,v in zip(root,root[1:]+root[:1]):
            sigma[u] = 3*(v//3)+3-v%3
    for row,u,v in legs:
        for i,j in zip([u]+row,row):
            sigma[i] = 3*(j//3)+3-j%3
        sigma[row[-1]] = v
    return CycleContacts.triangle_system(sigma),legs


def independent_orders(h,legs,leaves):
    # Census on the actual permutation, without bound propagation.
    first = legs[0][0][-2]
    fixed = 3*len(legs)
    totals = [0,0]
    for row in product(range(-1,3),repeat=len(legs)):
        active = {3*i+j for i,j in enumerate(row) if j>=0}
        def allowed(u):
            t = h.sigma[u]
            return row[t//3] not in (-1,t%3)
        if any(h.sigma[u]<fixed and not allowed(u) for u in active):
            continue
        ranges = [range(len(seq) if u in active else 0,
                        (len(seq) if allowed(seq[-1]) else 0)+1)
                  for seq,u,v in legs]
        for lengths in product(*ranges):
            chosen = {i for k,(seq,u,v) in zip(lengths,legs) for i in seq[len(seq)-k:]}
            if len({i//3 for i in chosen})!=len(chosen):
                continue
            count = ((1<<leaves)+int(legs[0][0][-1] not in chosen)) if leaves else 1
            totals[first in chosen]+=count
    return tuple(totals)


def dense():
    for d,t,seed,leaves in ((4,2,73,0),(4,2,247,83),(6,1,9317,0)):
        h,l = crossing_orders(d,t,seed,leaves)
        m = tap(h,l)
        target = independent_orders(h,l,leaves)
        s = ExactPaths(h.triples,m)
        print("dense",d,t,seed,leaves,target,s.stats,len(s.adj))
        assert s.counts==target
        assert not s.cut and s.stats['max upper']>1
        if leaves:
            assert len(s.adj)==leaves+1 and max(b.bit_count() for b in s.adj)==leaves
            assert forest_count(s.adj,(1<<len(s.adj))-1)==(1<<leaves)+1
            try:
                PathSampler(h.triples,m)
            except ValueError as e:
                assert "degree-five" in str(e)
            else:
                raise AssertionError("expected rejection above degree 5")
        for b,z in enumerate(target):
            for r in (0,z//2,z-1):
                assert (m in s.unrank(r,bit=b))==b


def previous():
    for t,n,rev in ((4,1,True),(128,1,False),(32,3,True),(128,2,True)):
        h,l,_ = fixture(t,n,reverse=rev)
        for inv in (False,True):
            m = tap(h,l,inverted=inv)
            s = ExactPaths(h.triples,m)
            expected = power(t,n,inv,rev)[::(-1 if inv else 1)]
            print("connected",t,n,rev,inv,s.counts,s.stats)
            assert s.counts==expected
            for b,z in enumerate(s.counts):
                for rank in (0,z//2,z-1):
                    word = s.unrank(rank,bit=b)
                    assert (m in word)==b
                    assert all(len({h.triples[i][j] for i in word})==len(word) for j in range(3))
    path = nx.MultiGraph(nx.path_graph(11))
    path.add_edge(9,10)  # A one-position orbit would repeat a contact.
    for g in (nx.complete_graph(5),nx.wheel_graph(6),nx.cycle_graph(8),path):
        h,l,_ = fixture(3,graph=g)
        m = tap(h,l)
        s = ExactPaths(h.triples,m)
        legal = Counter()
        for mask in range(1<<len(g)):
            if all(not (mask>>i & mask>>j & 1) for i,j in g.edges()):
                legal[mask&1]+=1
        assert s.counts==(12*legal[0]+6*legal[1],6*legal[0])
        assert len({s.unrank(j) for j in range(sum(s.counts))})==sum(s.counts)
        print("residual",len(g),g.size(),s.stats['cutset'],s.counts)


if __name__=="__main__":
    signed()
    dense()
    previous()
    ranked()
