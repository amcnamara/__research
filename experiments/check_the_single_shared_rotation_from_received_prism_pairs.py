"""One actual exceptional unit in the seven/eight certificate and sign controls."""
from fractions import Fraction as F
from random import Random
from sys import argv
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_one_unattenuated_seven_from_numbered_prism_comparisons import (
    carrier,program,recover,exact,RoutedLatin,stopped,spaced,
)
from check_unit_degree_seven_at_a_both_absent_prism_rotation import exact as sectors
from one_unattenuated_seven_at_the_measured_prism_edge import estimate as at_root
from one_unmarked_unit_exception_at_the_prism_pair import (
    estimate,ReceivedJoin,RotationFactors,marker_bounds,active_graph,local,eligible,
)


def common(inv,m=4):
    # 2 is exceptional. Four ordinary common neighbors see hubs 7:11.
    # All six half-weight hubs see the exceptional site and m exterior sites.
    g = nx.Graph([(0,1)])
    g.add_edges_from((u,v) for u in (0,1) for v in range(2,7))
    g.add_edges_from((u,v) for u in range(3,7) for v in range(7,11))
    g.add_edges_from((u,v) for u in [2,*range(13,13+m)] for v in range(7,13))
    unary = [(v,) for v in range(7,13)]
    u,v = F(3,2)**6,F(3,2)**2
    p = 1<<m
    # Columns: unmarked, marked. Rows: z absent, z present.
    rows = ((2*(p+u-1),16*(p+v-1)+u-v),(0,16*p))
    assert all(F(64*x).denominator==1 for row in rows for x in row)
    table = tuple(tuple(int(64*x) for x in row) for row in rows)
    return g,program(list(g.edges)+unary,inv),table


def audit(rec,g,table,enumerate_all=False):
    counts = tuple(map(sum,zip(*table)))
    f = RotationFactors(rec.triples,rec.marker)
    w,a = active_graph(f)
    ports,_ = f.tables[f.at]
    z = eligible(w,a,ports)
    assert len(a[z])==8 and set(ports)<=a[z] and f.scalar==1
    assert nx.is_isomorphic(g,nx.Graph(a))
    assert sorted(w.values())==[F(1,2)]*6+[1]*(len(g)-6)
    b = marker_bounds(rec.triples,rec.marker)
    true = F(counts[1-rec.inverted],sum(counts))
    miss = abs(b.coin(rec).probability()-true)
    assert miss>F(1,4)
    for method in (stopped,spaced,at_root,lambda r:RoutedLatin(r.triples,r.marker)):
        try:
            method(rec)
        except ValueError as err:
            assert any(k in str(err) for k in ("unpaid","too close","cap","pendant")),err
        else:
            raise AssertionError("earlier reader accepted")
    if enumerate_all:
        assert counts==exact(f)
        by = [[0]*2 for _ in range(2)]
        for s in range(1<<len(w)):
            if all(not (s>>i & s>>j & 1) for i,j in f.edges):
                weight = 1<<sum(t<1 and not (s>>v&1) for v,t in w.items())
                by[s>>z&1][int(all(not (s>>v&1) for v in ports))] += weight
        assert tuple(map(tuple,by))==table
    coin,h,n = estimate(rec)
    assert abs(coin.probability()-true)<=coin.error<F(1,4)
    print("cells sign table truth miss guarantee depth visits",b.cells,rec.inverted,
          table,true,float(miss),float(coin.error),h,n)
    return f,counts


def bundles():
    for inv in (0,1):
        g,p,table = common(inv)
        job,reader,obs,tap = carrier(p)
        rec = ReceivedJoin(reader,{},obs,tap)
        assert rec.inverted==inv and rec.program==p and rec.unit==job.ground_factor
        f,counts = audit(rec,g,table)
        assert F(*rec.floor_counts(counts))==F(*counts)**(-1 if inv else 1)
        n = rec.law.N
        print("N,pairs,tap",n,len(obs),tap)
        w,a = active_graph(f)
        ports,_ = f.tables[f.at]
        z = eligible(w,a,ports)
        rng = Random(61877)
        for active in (z,ports[0],None):
            picks = [e for ids,tbl in f.tables for e in
                     rng.choice(tbl[tuple(int(v==active) for v in ids)])]
            word = rec.lift(picks,rng)
            bits = np.frombuffer(word.to_bytes((30*n+7)//8,"little"),dtype=np.uint8)
            names = 1^np.unpackbits(bits,bitorder="little")[:30*n]
            assert all(names[i-1]^names[j-1]==t for (i,j),t in obs)
            spins = names.reshape(n,30).sum(axis=1)%2
            spin = int.from_bytes(np.packbits(spins,bitorder="little").tobytes(),"little")
            assert rec.law.energy(spin)==rec.law.floor
            pair = tuple(int(names[v-1]) for v in tap)
            assert pair[0]^pair[1]==int(active not in ports)^inv
            print("z,mark,tap",int(active==z),int(active not in ports),pair)
        del rec,reader,job


def shared(d,side,k=19):
    g = nx.complete_graph(3)
    unary = []
    for v in range(3):
        for _ in range(4 if v<2 else d-2):
            j = len(g)
            g.add_edge(v,j)
            unary.append((j,))
            if (v==2)==side:
                for _ in range(k):
                    t = len(g)
                    g.add_edge(j,t)
                    unary.append((t,))
    cells = list(g.edges)+unary
    for inv in (0,1):
        p = program(cells,inv)
        f = RotationFactors(*recover(p))
        w,a = active_graph(f)
        assert p.inverted==inv and sorted(w.values())==[F(1,2)]*len(unary)+[1]*3
        assert len(f.edges)==g.number_of_edges()
        assert sorted(len(a[v]) for v in w if w[v]==1)==[6,6,d]
    g.remove_edges_from([(0,1),(0,2),(1,2)])
    for v, in unary:
        g.add_edge(v,len(g))
    # Count the three independent components with their roots fixed.
    (a,b),(c,e),(f,h) = (sectors(g.subgraph(nx.node_connected_component(g,i)),i)
                          for i in range(3))
    present = h*a*c
    absent = f*(a*c+b*c+a*e)
    p = F(a*c*(f+h),absent+present)
    mixture = F(present,absent+present)
    assert p==mixture+(1-mixture)*F(a*c*f,absent)
    assert p==1/(1+(F(b,a)+F(e,c))/(1+F(h,f)))
    print("shared d side cells deletion occupied-mass membership",
          d,side,len(cells),float(F(a*c*f,absent)),float(mixture),float(p))
    return p


def order_checks():
    # Ensure that z can appear via several paths beginning with siblings.
    tested = 0
    rng = Random(39407)
    for d,mixed,near in ((8,False,0),(8,False,1),(8,False,2),
                         (7,True,0),(7,True,2),(7,True,-1)):
        for _ in range(24):
            z = 11
            g = nx.Graph([(0,1)])
            g.add_nodes_from(range(12))
            nbh = ([1] if near<0 else list(range(near)))
            nbh += rng.sample(list(range(2,z)),d-len(nbh))
            g.add_edges_from((z,j) for j in nbh)
            for i,j in [(v,u) for v in (0,1) for u in nbh if u>1]:
                if g.degree(i)<6:
                    g.add_edge(i,j)
            for i,j in rng.sample([(i,j) for i in range(11) for j in range(i)],20):
                if max(g.degree(i),g.degree(j))<6:
                    g.add_edge(i,j)
            a = {v:set(row) for v,row in g.adj.items()}
            w = {i:F(1) for i in g}
            if mixed:
                w[1] = F(1,2)
            assert eligible(w,a,(0,1))==z
            mass = [0,0]
            for s in range(4096):
                if all(not (s>>u & s>>v & 1) for u,v in g.edges):
                    mass[int(s&3==0)] += 2-int(mixed and s&2!=0)
            p = F(mass[1],sum(mass))
            for h in (0,1,2,5):
                (l,u),_ = local(w,a,(0,1),z,h)
                assert l<=p<=u
            assert u-l<F(1,2)
            tested += 1
    print("exact repeated-path controls",tested)


def finite():
    order_checks()
    for inv in (0,1):
        for m in (4,7):
            g,p,table = common(inv,m)
            tr,mark = recover(p)
            rec = SimpleNamespace(triples=tr,marker=mark,inverted=inv,
                                  law=SimpleNamespace(q=F(1,1<<2000),N=10))
            audit(rec,g,table,enumerate_all=(m==4))
    for d in (7,18):
        diff = shared(d,True)-shared(d,False)
        print("diff",float(diff))
        assert (diff<F(1,2))==(d==7)


if __name__=="__main__":
    if argv[1:]==["bundles"]:
        bundles()
    else:
        finite()
