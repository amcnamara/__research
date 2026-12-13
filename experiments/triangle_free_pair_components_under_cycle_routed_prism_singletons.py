"""Make the fixed paired graph simple and triangle-free, optionally also planar.

Only the paired graph has to meet these extra restrictions. The contact graph
itself remains a connected simple bipartite cubic graph.
"""
from collections import Counter
from itertools import permutations
from random import Random

import networkx as nx

from a_three_way_copy_in_simple_bipartite_prism_exchanges import E,bipartite
from fixed_pairs_and_cycle_routed_singletons_in_the_measured_prism import (
    FixedPairs,PairedGraph,guard)
from seeded_exact_one_ports import solutions


class Leaves:
    def __init__(self,d):
        # d=3 gives K3,3. d=4 removes a perfect matching from K4,4 to give the cube.
        assert d in (3,4)
        self.d = d
        base = [tuple((i+j)%d for j in range(3)) for i in range(d)]
        self.pms = [p for p in permutations(range(d)) if p[0]!=0 and all(
            j in base[i] for i,j in enumerate(p))]
        self.P = len(self.pms)
        assert self.P==4+2*(d-3)
        size = 2*d+1
        def z(i):
            return size*i+2*d
        rows = [(z(i),z(i+1)) for i in range(0,6,2)]
        s = 6*size
        for i in range(6):
            for a,near in enumerate(base):
                for b in near:
                    endpoint = z(i) if (a,b)==(0,0) else size*i+d+b
                    rows.append((size*i+a,endpoint,s+d*i+a))
        t = s+6*d
        for i in range(6):
            rows.append((z(i),size*i+d,t+i//3))
        self.rows = rows
        self.net = bipartite((2,)*len(rows),(E,)*(t+2),rows)
        self.net.graph()
        self.count = self.P**6*2**(6*d)*9

    def fill(self,rank):
        if not 0<=rank<self.count:
            raise ValueError("leaf index out of range")
        left = [3]*3
        d = self.d
        for i in range(6):
            rank,k = divmod(rank,self.P)
            for a,b in enumerate(self.pms[k]):
                modes = [0,0,0]
                active = (b-a)%d
                modes[active] = 3
                rank,j = divmod(rank,2)
                modes[(active+1+j)%3] = 4
                left.extend(modes)
        for _ in range(2):
            rank,j = divmod(rank,3)
            left.extend(4*int(a==j) for a in range(3))
        assert rank==0 and len(left)==len(self.rows)
        right = [0]*(len(left)-1)
        for (i,a),(j,b) in self.net.links:
            right[j-len(left)] |= ((left[i]>>a)&1)<<b
        assert set(right)<={1,2,4}
        return tuple(left+right)

    def args(self):
        return dict(zero=self.net,zero_lift=self.fill,multiplicity=self.count)


def verify(h,g,shape,rank,active):
    choice = h.selection(active,rank)
    assert h.decode(choice)==active
    # Ignore the individual singleton choices and apply the recovered weight formula.
    matched = {v for v,opts in g.tied.items() if set(opts[2].labels)<=choice}
    n,m = g.weight(matched)
    assert (n==0)==(1 in choice)
    assert n+m==(2**(6*shape.d)*9)**h.r and (n+m)*shape.P**(6*h.r)==h.radix


def check_graph(h,shape):
    d = shape.d
    g = PairedGraph(h.triples,1)
    simple = nx.Graph(g.graph)
    assert simple.size()==g.graph.size()
    assert not sum(nx.triangles(simple).values())
    assert Counter(map(len,nx.connected_components(simple)))=={
        1:(6*d+2)*h.r,4:h.r,4*d+2:3*h.r}
    for c in nx.connected_components(simple):
        if len(c)>4:
            sub = simple.subgraph(c)
            assert len(list(nx.bridges(sub)))==1
            assert nx.check_planarity(sub)[0]==(d==4)
            assert not nx.is_bipartite(sub)
    return g


def test(d):
    shape = Leaves(d)
    rng = Random(20261213)
    assert len({shape.fill(i) for i in [0,shape.count-1]+[
        rng.randrange(shape.count) for _ in range(128)]})==130
    # Each degree-three vertex in a paired component must be matched.
    # Enumerate one entire joined pair of odd leaves independently.
    graph = nx.Graph((x,y) for x,y,*_ in shape.rows if x<2*(2*d+1) and y<2*(2*d+1))
    bridge, = nx.bridges(graph)
    def enumerate_pm(remaining):
        if not remaining:
            yield ()
            return
        i = min(remaining)
        for j in graph[i]:
            if j in remaining:
                yield from (((i,j),)+rest for rest in enumerate_pm(remaining-{i,j}))
    pms = list(enumerate_pm(set(graph)))
    assert len(pms)==shape.P**2
    assert all(any(set(edge)==set(bridge) for edge in pm) for pm in pms)
    print("leaf",2*d+1,"pairings of two leaves",len(pms),"extensions",shape.count)
    for rows in (((0,1,2),)*3,((0,1,1),(0,2,2),(0,1,2))):
        h = FixedPairs(rows,**shape.args())
        g = check_graph(h,shape)
        for a in ([{0},{1},{2}] if rows[0][1]!=rows[0][2] else [{0}]):
            for k in (0,h.radix-1,rng.randrange(h.radix)):
                verify(h,g,shape,k,a)
    for cnf,goal in [(((1,-1),),(1,4)),(((1,),(-1,)),(1,0))]:
        init,h = guard(1,cnf,1,**shape.args())
        g = check_graph(h,shape)
        counts = Counter()
        for a in solutions(h.rows):
            bit = init.program.marker-1 in a
            counts[bit]+=1
            for k in (0,h.radix-1,rng.randrange(h.radix)):
                verify(h,g,shape,k,a)
                chosen = h.selection(a,k)
                assert (10 in chosen)==bit==(9 not in chosen)
        assert (counts[0],counts[1])==goal
        print("guard",len(h.net.types),"cells",len(h.triples),"triples",goal)


if __name__=="__main__":
    test(3)
    test(4)
