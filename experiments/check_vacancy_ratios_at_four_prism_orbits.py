"""Layer certificate and legal open-path controls on both sides of the price."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from random import Random

import networkx as nx

from exact_counts_from_competing_prism_path_bounds import ExactPaths
from four_closed_orbits_at_one_measured_prism_triangle import (
    FourContacts,D,K,R,WIDTH,Ratios)
from one_open_triangle_at_the_degree_six_prism_marker import CycleContacts,contacts,signed
from one_fixed_singleton_per_triangle_in_the_measured_prism import EffectiveGraph


def paths(g,ids,perm=(1,0,2),free_tail=None):
    """An entry on a path is the orbit it excludes at that position.

    If free_tail is set and the third path is empty, make a neutral third
    path with a forced-off partner, or pair it with a self-blocked second path.
    """
    sigma = [None]*3
    seqs = [[],[],[]]
    orbits = {v:[] for v in g}
    def meet(x,y):
        j = len(sigma)
        sigma.extend((j,None,None))
        x.append(j+1)
        y.append(j+2)
    for row,touched in zip(seqs,ids,strict=True):
        for v in touched:
            meet(row,orbits[v])
    for a,b in g.edges():
        meet(orbits[a],orbits[b])
    if free_tail is not None:
        assert not seqs[2] and free_tail>=2
        line = seqs[1] if not seqs[1] else []
        if line is not seqs[1]:
            orbits[None] = line
        meet(line,line)
        last = line.pop()
        for _ in range(free_tail):
            meet(line,seqs[2])
        if line is not seqs[1]:
            line.insert(2,last)
        else:
            line.append(last)
    def point(x,y):
        assert x//3!=y//3
        sigma[x] = 3*(y//3)+3-y%3
    for row in orbits.values():
        assert len(row)>=2
        for x,y in zip(row,row[1:]+row[:1]):
            point(x,y)
    for i,row in enumerate(seqs):
        for x,y in zip([i]+row,row):
            point(x,y)
        sigma[row[-1]]=perm[i]
    return CycleContacts.triangle_system(sigma)

def front(pairs):
    """Outermost intervals. All child maps preserve containment."""
    high = {}
    for l,u in pairs:
        high[l] = max(high.get(l,-1),u)
    best = -1
    for l,u in sorted(high.items()):
        if u>best:
            yield l,u
            best = u


def layers():
    states = [(D//32,D)]
    data = []
    for level in range(3):
        intervals = [(D,D)]
        for i in range(6):
            intervals = list(front((l*D//(D+b),(u*D+D+a-1)//(D+a))
                                   for l,u in intervals for a,b in [(0,0)]+states))
            if i==4:
                below = intervals
        r,a,b = max((F(D+u,D+l),l,u) for l,u in intervals)
        print("layers,children,roots,ratio,witness",level+1,len(below),len(intervals),r,a,b)
        data.append((len(below),len(intervals),r,a,b))
        states = below
    assert data==[(6,7,F(7503,4160),128,6814),(42,50,F(7503,4195),198,6814),
                  (339,411,R,198,6291)]
    assert K<9 and WIDTH/2+F(2,4096)<F(24923,100000)
    print("total factor,width,error",float(K),float(WIDTH),float(WIDTH/2+F(2,4096)))


def allsets(g):
    for bits in product((0,1),repeat=len(g)):
        if all(not(bits[a] and bits[b]) for a,b in g.edges()):
            yield frozenset(v for v in g if bits[v])


def atlas():
    rng = Random(5063)
    total = roots = 0
    for g in nx.graph_atlas_g():
        if not 1<=len(g)<=6:
            continue
        model = Ratios({v:set(g[v]) for v in g})
        hist = list(allsets(g))
        n = len(g)
        for _ in range(16):
            shared = frozenset(rng.sample(range(n),max(n-4,0)))
            terms = [Counter() for _ in range(2)]
            for term in terms:
                for _ in range(4):
                    A = shared|frozenset(v for v in g if rng.randrange(2))
                    term[A]+=rng.randrange(1,28)
            a,b = (sum(m*sum(I.isdisjoint(drop) for I in hist) for drop,m in t.items())
                   for t in terms)
            l,u = model.sectors(*terms)
            assert l<=F(b,a+b)<=u
            total+=1
        roots+=model.stats['roots']
    print("exact comparisons, independent cavity calls",total,roots)


def regular(depth):
    """Four six-branch trees. Duplicate leaf edges for legal moving orbits."""
    g = nx.MultiGraph()
    roots = []
    for _ in range(4):
        roots.append(len(g))
        g.add_node(roots[-1])
        layer = [roots[-1]]
        for j in range(depth):
            new = []
            for u in layer:
                for _ in range(5 if j else 6):
                    v = len(g)
                    new.append(v)
                    g.add_edge(u,v)
                    if j==depth-1:
                        g.add_edge(u,v)
            layer = new
    r = F(1)
    for _ in range(depth-1):
        r = (1+r)**-5
    return g,roots,(1+r)**-6


def insist_failure(msg,op):
    try:
        op()
    except ValueError as e:
        assert msg in str(e),str(e)
        return
    raise AssertionError("unexpected pass")


def trees():
    from pricing_open_implication_paths_at_a_numbered_prism_marker import PathSampler
    both = []
    for depth in (2,3):
        g,v,r = regular(depth)
        h = paths(g,(v,(),()),free_tail=2)
        p = 3/(3+(1+r)**4)
        both.append(p)
        print("depth,n,triples,exact",depth,len(g),len(h.triples),float(p))
        a,b = ExactPaths(h.triples,9*h.n+2).counts
        assert F(b,a+b)==p
        for inv in (False,True):
            s = FourContacts(h.triples,9*h.n+(0 if inv else 2))
            assert len(s.contacts)==4 and s.ratios.stats['distance']==4
            l,u = s.interval
            assert l<=(1-p if inv else p)<=u
            print("     inverse,lower,upper",inv,float(l),float(u))
    assert both[1]-both[0]>F(52,100)
    print("radius-two gap",float(both[1]-both[0]))
    insist_failure("degree",lambda:PathSampler(h.triples,9*h.n+2))
    insist_failure("one self-opposite",lambda:EffectiveGraph(h.triples,9*h.n+2))
    # X and Y both delete the same four roots. One occurs twice on X.
    h = paths(g,(v+v[:1],v,()),free_tail=15)
    s = FourContacts(h.triples,9*h.n+2)
    a = frozenset(s.contacts)
    assert s.terms==(Counter({a:16,frozenset():1}),Counter({a:16}))
    assert s.disabled.bit_count()==1 and s.ratios.stats['common']==4
    x,y = s.ratios.ratio(a,frozenset())
    naive = 16*(y-x)/(1+16*x+16*y)
    t = 16/(1+r)**4
    l,u = s.interval
    print("same four, repeated",float(t/(1+2*t)),float(l),float(u),float(naive))
    assert l<=t/(1+2*t)<=u and naive>F(1,2)
    h = paths(g,(v[:2],v[2:],()),free_tail=15)
    s = FourContacts(h.triples,9*h.n+2)
    assert s.ratios.stats['distance']==4 and not s.ratios.stats['common']
    t = 16/(1+r)**2
    l,u = s.interval
    assert l<=t/(1+2*t)<=u
    print("disjoint halves",float(l),float(u))
    h = contacts(nx.windmill_graph(3,3),0,5,4)
    insist_failure("four different",lambda:FourContacts(h.triples,9*h.n+2))


def blocks(n):
    """Linear minimum cut to forests. An independent strip DP knows the blocks."""
    from exact_counts_from_competing_prism_path_bounds import orbit_cut
    g = nx.Graph()
    for i in range(n):
        g.add_edges_from(combinations(range(6*i,6*i+6),2))
        if i:
            g.add_edge(6*i-5,6*i)
    v = [6*(i*n//4)+2 for i in range(4)]
    def count(delete):
        a,b = 1,0
        for i in range(n):
            # a: right endpoint absent, b: right endpoint present. The left
            # endpoint can be selected only after a vacant right endpoint.
            a,b = a+(5-int(delete and 6*i+2 in v))*(a+b),a+b
        return a+b
    a,b = count(False),3*count(True)
    h = paths(g,(v,(),()),free_tail=2)
    s = FourContacts(h.triples,9*h.n+2)
    touch = [set() for _ in s.orbits]
    for i,j in s.delete:
        touch[j].add(i)
    cut,_ = orbit_cut(s.adj,s.disabled,touch)
    l,u = s.interval
    assert cut.bit_count()>=4*n and l<=F(b,a+b)<=u
    print("blocks,labels,cut,lo,p,hi",n,len(h.triples),cut.bit_count(),
          float(l),float(F(b,a+b)),float(u))


def marks():
    total = Counter()
    for perm,den in (((1,0,2),26),((1,2,0),41)):
        h = paths(nx.empty_graph(4),((0,1,2,3),(0,1),(2,3)),perm)
        assert signed(h).program.default is not None
        for j in range(len(h.triples)):
            try:
                s = FourContacts(h.triples,j)
            except ValueError as e:
                assert "free closed" in str(e)
                total['refuse']+=1
                continue
            a,b = ExactPaths(h.triples,j).counts
            assert a+b==den and s.interval==(F(b,den),)*2
            total['exact']+=1
            total['zero']+=int(not b)
    assert min(total.values()) and len(total)==3
    print("all marks",total)


if __name__=="__main__":
    layers()
    atlas()
    trees()
    for n in (4,16,64):
        blocks(n)
    marks()
