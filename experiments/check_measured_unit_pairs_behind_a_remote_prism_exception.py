"""Sector contraction, paid and unpaid cuts, and signed physical completions."""
from collections import Counter
from fractions import Fraction as F
from math import prod
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_one_unattenuated_seven_from_numbered_prism_comparisons import (
    program,recover,carrier,stopped,spaced,exact,RoutedLatin,
)
from one_unattenuated_seven_at_the_measured_prism_edge import estimate as at_root
from one_unmarked_unit_exception_at_the_prism_pair import estimate as limited
from delaying_shared_neighbors_of_a_remote_prism_exception import (
    ReceivedJoin,RotationFactors,active_graph,marker_bounds,select,estimate,local,
)


def shared(inv,m=5):
    g = nx.Graph([(0,1)])
    g.add_edges_from((v,t) for v in (0,1) for t in range(2,7))
    g.add_edges_from((v,t) for v in range(7,11) for t in [*range(2,7),*range(11,11+m)])
    nx.add_cycle(g,range(11,11+m))
    cells = list(g.edges)+[(v,) for v in (8,9,10)]
    s,t = 2,1
    for _ in range(m):
        s,t = t,s+t
    # 7 is z, 8..10 are discounted. If the hubs are all vacant there
    # are s choices of exterior and 32 choices between the two roots.
    rows = ((16*s+38,256*s+19),(54,27))
    return g,program(cells,inv),rows


def prior(rec):
    for name,method in (("spacing",spaced),("first discount",stopped),
                        ("marked",at_root),("limited",limited),
                        ("pruning",lambda r:RoutedLatin(r.triples,r.marker))):
        try:
            method(rec)
        except ValueError as err:
            assert any(m in str(err) for m in ("too close","unpaid","cap","placement","pendant")),err
        else:
            raise AssertionError(name+" accepted")


def small(g,rec,rows):
    prior(rec)
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    roots,_ = f.tables[f.at]
    z = select(w,a,roots)
    assert set(roots).isdisjoint(a[z]) and len(a[z])==len(g)-6
    assert nx.is_isomorphic(g,nx.Graph(a)) and f.scalar==1
    assert sorted(w.values())==[F(1,2)]*3+[1]*(len(g)-3)
    ground = tuple(map(sum,zip(*rows)))
    if len(g)<=16:
        assert exact(f)==ground
        by = [[0,0],[0,0]]
        for s in range(1<<len(w)):
            if all(not (s>>u & s>>v & 1) for u,v in f.edges):
                by[s>>z&1][int(all(not (s>>j&1) for j in roots))] += 1<<sum(
                    v<1 and not (s>>j&1) for j,v in w.items())
        assert tuple(map(tuple,by))==rows
    true = F(ground[1-rec.inverted],sum(ground))
    b = marker_bounds(rec.triples,rec.marker)
    miss = abs(true-b.coin(rec).probability())
    assert miss>F(1,4)
    coin,h,calls = estimate(rec)
    assert abs(true-coin.probability())<=coin.error<F(1,4)
    est,n = local(w,a,roots,z,h,pay=False)
    print("cells,sign,d,ground,truth,old miss,bound,depth,calls,unpaid",
          b.cells,rec.inverted,len(a[z]),ground,true,float(miss),
          float(coin.error),h,calls,float(est[1]-est[0]))
    return f,ground,z


def model(p):
    t,m = recover(p)
    cells = len(t)//9
    n = 76*((3+243*cells+5)//6)
    return SimpleNamespace(triples=t,marker=m,inverted=p.inverted,
                           law=SimpleNamespace(q=F(1,1<<(14*n+217)),N=n))


def bundles():
    for inv in (0,1):
        g,p,rows = shared(inv)
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.inverted==inv and rec.program==p and rec.unit==job.ground_factor
        f,ground,z = small(g,rec,rows)
        assert F(*rec.floor_counts(ground))==F(*ground)**(-1 if inv else 1)
        n = rec.law.N
        print("N,pairs,tap",n,len(obs),tap)
        x = f.tables[f.at][0][0]
        rng = Random(118403)
        for active in (set(),{z},{x},{x,z}):
            picks = [e for ids,tbl in f.tables for e in
                     rng.choice(tbl[tuple(int(v in active) for v in ids)])]
            word = rec.lift(picks,rng)
            bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
            assert all(names[i-1]^names[j-1]==t for (i,j),t in obs)
            spins = names.reshape(n,30).sum(axis=1)%2
            spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
            assert rec.law.energy(spin)==rec.law.floor
            pair = tuple(int(names[v-1]) for v in tap)
            assert pair[0]^pair[1]==int(x not in active)^inv
            print("z,mark,tap",int(z in active),int(x not in active),pair)
        del job,reader,rec


def private(inv):
    g = nx.Graph([(0,1)])
    for i in range(10):
        v,w = i+3,i+13
        g.add_edges_from((v,j) for j in [int(i>=5),2,w,23,24,25])
        g.add_edges_from((w,j) for j in range(26,31))
    cells = list(g.edges)+[(v,) for v in range(23,31)]
    rec = model(program(cells,inv))
    prior(rec)
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    roots,_ = f.tables[f.at]
    z = select(w,a,roots)
    assert len(a[z])==10 and sum(t<1 for t in w.values())==8
    assert nx.is_isomorphic(g,nx.Graph(a))
    # Two sets of hubs, the first blocks each v, the second blocks each w.
    by = [[0,0],[0,0]]
    for use in range(2):
        for i,di in enumerate((8,19)):
            for j,dj in enumerate((32,211)):
                open_w = 2-j
                free = open_w+int(not (i or use))
                by[use][1] += di*dj*free**10
                by[use][0] += di*dj*2*free**5*open_w**5
    counts = tuple(map(sum,zip(*by)))
    b = marker_bounds(rec.triples,rec.marker)
    trace = Counter()
    (l,u),_ = local(w,a,roots,z,18,pay=False)
    assert min(u,b.refined[1])-max(l,b.refined[0])>F(1,2)
    (lo,hi),_ = local(w,a,roots,z,18,trace=trace)
    assert len(trace)==5 and sum(trace.values())==10
    ground = F(counts[1],sum(counts))
    assert lo<=ground<=hi and hi-lo<F(1,2)
    assert lo>=l and hi<=u
    coin,h,n = estimate(rec)
    assert abs(coin.probability()-F(counts[1-inv],sum(counts)))<=coin.error<F(1,4)
    print("private cells,sign,table,true,unpaid,paid,trace,h,n",
          len(cells),inv,by,ground,float(u-l),float(hi-lo),trace,h,n)


def all_counts(multiplicity=1):
    """Compare to both z sectors on all joint incidence patterns."""
    rng = Random(69133)
    checked = 0
    for c in range(6):
        for i in range(6-c):
            for j in range(i+1):
                n = max(7,i+j+c)
                g = nx.Graph([(0,1)])
                g.add_edges_from((2,u) for u in range(3,n+3))
                g.add_edges_from((0,u) for u in range(3,3+i+c))
                g.add_edges_from((1,u) for u in range(3+i,3+i+j+c))
                # Put unprotected unit paths through both private and shared vertices.
                if i+c<5:
                    nx.add_path(g,[0,n+3,3])
                if j+c<5:
                    nx.add_path(g,[1,n+4,n+2])
                for _ in range(15):
                    x,y = rng.sample([v for v in g if v>2],2)
                    if max(g.degree(x),g.degree(y))<6-int(multiplicity>1):
                        g.add_edge(x,y)
                a = {v:set(row) for v,row in g.adj.items()}
                w = {v:F(1) if v<=n+2 or rng.getrandbits(1) else F(1,2) for v in g}
                assert select(w,a,(0,1))==2
                assert len(a[0]&a[1]&a[2])==c and len(a[0]&a[2])==i+c
                assert len(a[1]&a[2])==j+c
                # Count all states after deleting x,y,z, keeping all three events.
                sites = sorted(set(g)-{0,1,2})
                ban = {u:sum(1<<v for v in a[u]) for u in g}
                events = Counter()
                for pattern in range(1<<len(sites)):
                    s = sum(1<<u for r,u in enumerate(sites) if pattern>>r&1)
                    hits = [u for u in sites if s>>u&1]
                    if all(s&ban[u]==0 for u in hits):
                        events[tuple(int(s&ban[v]==0) for v in range(3))] += prod(w[u] for u in hits)
                weights = [sum(v for bits,v in events.items() if all(bits[u] for u in ids))
                           for ids in ((),(0,),(1,),(2,),(0,2),(1,2))]
                n0,x,y,n1,x1,y1 = weights
                p = F(n0+multiplicity*n1,n0+x+y+multiplicity*(n1+x1+y1))
                for h in (0,1,2,4,8,18):
                    (l,u),visits = local(w,a,(0,1),2,h,multiplicity=multiplicity)
                    assert l<=p<=u
                if multiplicity<=2:
                    assert u-l<F(1,2)
                checked += 1
    assert checked==56
    print("exact counts with repeated encounters",checked,"multiplicity",multiplicity)


def finite():
    all_counts()
    for inv in (0,1):
        for m in (5,15,100):
            g,p,rows = shared(inv,m)
            small(g,model(p),rows)
        private(inv)


if __name__=="__main__":
    if argv[1:]==["bundles"]:
        bundles()
    else:
        finite()
