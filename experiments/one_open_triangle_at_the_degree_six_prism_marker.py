"""Use a single exceptional triangle to read a product of orbit vacancies."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil
from random import Random
from types import SimpleNamespace

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Probe,cycle,factor,inserted,probe,square)
from one_fixed_singleton_per_triangle_in_the_measured_prism import (
    CycleContacts,Split,vacancy_probe)


def contacts(g,v,repeats=5,tail=4):
    if (g.is_multigraph() or g.is_directed() or v not in g or nx.number_of_selfloops(g)
        or not nx.is_connected(g) or any(not 2<=d<=6 for _,d in g.degree)
        or repeats<1 or tail<1):
        raise ValueError("expected a connected degree-two to six source and positive lengths")
    sigma = [None]*3
    signal,block,free = [],[],[]
    def meet(a,b):
        n = len(sigma)
        sigma.extend((n,None,None))
        a.append(n+1)
        b.append(n+2)

    def follow(a,b):
        assert a//3!=b//3
        sigma[a] = 3*(b//3)+3-b%3
    for _ in range(repeats):
        orbit = {j:[] for j in g}
        meet(signal,orbit[v])
        for i,j in g.edges():
            meet(orbit[i],orbit[j])
        for row in orbit.values():
            for a,b in zip(row,row[1:]+row[:1]):
                follow(a,b)
    meet(block,block)
    last = block.pop()
    for _ in range(tail):
        meet(block,free)
    block.append(last)
    for i,row,j in ((0,signal,1),(1,block,0),(2,free,2)):
        for a,b in zip([i]+row,row):
            follow(a,b)
        sigma[row[-1]] = j
    return CycleContacts.triangle_system(sigma)


def signed(h,inverted=False):
    rows = list(vacancy_probe(h).rows)
    a,b,c = rows[0]
    rows[0] = a,c,b
    return Split(rows,inverted=inverted,by_color=True)

def separation(error):
    """Return repeats, free positions, guaranteed sampler gap from a half."""
    error = F(error)
    if not 0<=error<F(1,2):
        raise ValueError("need error below one half")
    if error<=F(1,4):
        return 5,4,F(1,200)
    margin = F(1,2)-error
    h = 1
    while 2*F(4,5)**h>margin/4:
        h += 1
    return h,ceil(F(4,3)**h)-1,margin/2


def price(t):
    """Physical inventory for t paired triangles including the exceptional one."""
    v = 486*t
    m = 6*((3*v+3+5)//6)
    n = 38*m//3
    r = 2*n+31
    return dict(variables=v,old=m,bundles=n,observations=30*(2+4*v)+14,
                pins=90*n,pivots=n*(7*r+6)//2)


@dataclass(frozen=True)
class Comparison:
    base: Probe
    repeats: int
    tail: int

    def size(self):
        """Omit the old distance-four connector entirely."""
        p = self.base
        copies = 5**p.amplifier
        interior = (copies-1)//4
        vertices = interior+copies*(len(p.graph)+p.field.size)
        edges = interior+copies-1+copies*(p.graph.size()+p.field.size+
                                         sum(p.field.sides)+1)
        return vertices,edges

    def triangles(self):
        return 2+self.tail+self.repeats*(self.size()[1]+1)

    def inventory(self):
        return price(self.triangles())

    def signal(self):
        """Expand every child in a fresh branch. Small-size replay only."""
        p = self.base
        g = nx.Graph()

        def build(k):
            if not k:
                r = p.field.add(g)
                n = len(g)
                g.add_edges_from((n+x,n+y) for x,y in p.graph.edges())
                g.add_edge(r,n+p.root)
                return r
            r = len(g)
            g.add_node(r)
            for _ in range(5):
                g.add_edge(r,build(k-1))
            return r

        v = build(p.amplifier)
        assert self.size()==(len(g),g.size())
        return g,v

    def program(self,inverted):
        h = contacts(*self.signal(),self.repeats,self.tail)
        assert h.n==3*self.triangles()
        return signed(h,inverted).program


def physical(draw,decorated=False,inverted=False):
    """draw receives just the numbered SAT rows, pins, observations and two tap names."""
    def ask(job,trials):
        program = job.program(inverted)
        data = numbered(SimpleNamespace(job=program.prism()),Random(98603),decorated)
        hits = 0
        for _ in range(trials):
            a,b = draw(*data)
            hits += int(a^b)  # The inverted program reads the complemented singleton.
        return hits
    return ask


def estimate(g,eps,delta,ask,*,error=F(1,4)):
    """Same three vacancies per inserted edge, with the one-triangle threshold."""
    eps,delta = F(eps),F(delta)
    if not 0<eps<1 or not 0<delta<1:
        raise ValueError("errors must be strictly between zero and one")
    h,tail,margin = separation(error)
    if not g:
        return F(1)
    pieces = factor(g)
    z = F(1)
    for comp in nx.connected_components(pieces):
        z *= cycle(len(comp))
    m = 2*len(g)
    tau = eps/(200*m)
    total = 3*m*ceil(1/tau).bit_length()
    trials = ceil(ceil(total/delta).bit_length()/(2*margin**2))

    def read(src,x):
        lo,hi = F(1,2),F(1)
        while hi-lo>tau:
            threshold = (lo+hi)/2
            job = Comparison(probe(src,x,threshold,tau),h,tail)
            if 2*ask(job,trials)>=trials:
                hi = threshold
            else:
                lo = threshold
        return (lo+hi)/2

    for u,v in g.edges():
        if not pieces.has_edge(u,v):
            z *= inserted(read(pieces,u),read(pieces,v),read(square(pieces,v),u))
            pieces.add_edge(u,v)
    return z
