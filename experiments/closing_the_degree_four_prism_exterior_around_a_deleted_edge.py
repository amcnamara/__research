"""Two probes inside a bridgeless exterior of exact mean four.

The callback receives the numbered clauses, pins, equations and two
names. It must make fresh quarter-accurate draws under the true conditioning.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import partial
from math import ceil, prod

import networkx as nx

from no_leaves_in_the_fixed_density_prism_front import (
    FRONT, BACK, MID, SLACK, FixedFile, attached, invert, two_layers, fan,
    calibration, cells, boundary, advance,
)


CELL = ((0,1),(0,2),(0,4),(0,5),(0,6),(1,2),(1,3),
        (1,4),(2,5),(3,4),(3,5),(4,5),(4,6))
VACANT = (11,8,8,6)
OCCUPIED = (7,5,5,4)


def closed_front(g,r,k,a,b,h,*,attachment=partial(fan,8)):
    """Build one physical shore. Keep the same numbered degrees at both tilts."""
    if (r<1 or k not in (0,1) or not 0<=h<=a or b<1 or g.is_directed() or
            g.is_multigraph() or len(g)<7 or nx.number_of_selfloops(g) or
            not nx.is_connected(g) or any(d!=6 for _,d in g.degree())):
        raise ValueError("one simple connected six-regular component required")
    source = nx.convert_node_labels_to_integers(g)
    u,v = next(iter(source.edges))
    source.remove_edge(u,v)
    base,leaf = attachment()
    n = len(base)
    xs = []
    for _ in range(r):
        i = len(base)
        base.add_edges_from((i+j,i+l) for j,l in source.edges)
        m = i+len(source)
        base.add_edges_from((m+j,m+l) for j,l in CELL)
        base.add_edges_from([(i+u,m+2),(i+v,m+3)])
        xs.append(m+6)
    ys = []
    for _ in range(r):
        y = len(base)
        nx.add_cycle(base,(y,y+1,y+2))
        ys.append(y)
    base.add_edge(leaf,ys[0]+1)
    nx.add_path(base,xs+ys)
    for anchor in (xs if k else ys):
        i = len(base)
        nx.add_cycle(base,(i,i+1,i+2))
        base.add_edges_from([(anchor,i),(anchor,i+1)])
    front = cells(base,ys[-1],a,b,h)
    # The last dense exit closes to the FIRST copy, including when r=1.
    front.add_edge(len(front)-6,xs[0])
    if k:
        mapping = dict(zip(xs+ys,ys+xs,strict=True))
        numbered = nx.empty_graph(len(front))
        numbered.add_edges_from((mapping.get(i,i),mapping.get(j,j)) for i,j in front.edges)
        front = numbered
    assert set(front)==set(range(n+r*(len(g)+13)+8*a+12*b))
    assert front.number_of_edges()==n+r*(3*len(g)+24)+12*a+36*b
    return front


def dummy_strip(r,k):
    site = 3*4**(1-k),2**(1-k)
    return sum(advance(site,r-1,site))


def substitute(order,r,estimates,*,evaluate=partial(attached,8)):
    """A blocked probability and the vacant mass recover the original edge."""
    t,vacant = invert(order+6,r,estimates[0],F(estimates[1],1<<r),evaluate=evaluate)
    t = max(F(5,8),min(F(7,11),t))
    return max(F(1),vacant*(2-3*t))


@dataclass(frozen=True)
class Ring:
    population: int
    copies: int

    def __post_init__(self):
        if self.population<7 or self.copies<1 or self.copies%36:
            raise ValueError("bad population or replication")

    @property
    def budget(self):
        return FRONT+BACK+self.copies*(self.population+13)

    @property
    def outside(self):
        return 36*((64000*self.budget+35)//36)

    @property
    def order(self):
        return FRONT+self.outside

    def blocks(self,s):
        if not 7<=s<=self.population:
            raise ValueError("wrong source order")
        u,v = self.copies*(s+13),self.copies*(3*s+24)
        a,e = divmod(self.outside+v-3*u,12)
        b,f = divmod(self.outside+3*u-2*v,36)
        assert a>0 and b>0 and not e and not f
        assert u+8*a+12*b==self.outside
        assert v+12*a+36*b==2*self.outside
        return a,b

    def packet(self,g,k,h):
        a,b = self.blocks(len(g))
        front = closed_front(g,self.copies,k,a,b,h)
        back = calibration(self.order,attachment=partial(fan,7))
        budget = self.order+BACK
        return two_layers(front,back,services=3*budget,sources=7*budget)


class RingFile(FixedFile):
    def component(self,g,failure,sampler,rng,decorated):
        r = self.size.copies
        a,b = self.size.blocks(len(g))
        trials = ceil(2*(ceil(2*a.bit_length()/failure).bit_length()+1)/SLACK**2)

        def read(k):
            def answer(h):
                packet = self.size.packet(g,k,h)
                data = self.receive(packet,decorated,rng)
                hits = 0
                for _ in range(trials):
                    u,v = sampler(*data)
                    hits += u^v
                return F(hits,trials)>MID
            return boundary(a,b,self.back,answer,dummy_strip(r,k))[1]

        return substitute(len(g),r,(read(0),read(1)))


def count_regular(graph,eps,failure,sampler,rng,*,decorated=False):
    eps,failure = F(eps),F(failure)
    if (not 0<eps<1 or not 0<failure<1 or graph.is_directed() or
            graph.is_multigraph() or nx.number_of_selfloops(graph) or
            any(d!=6 for _,d in graph.degree())):
        raise ValueError("need simple six-regular input and admissible tolerances")
    if not graph:
        return F(1)
    n = len(graph)
    reader = RingFile(Ring(n,36*ceil(6400*n/eps)))
    return prod(reader.component(graph.subgraph(c),failure/n,sampler,rng,decorated)
                for c in nx.connected_components(graph))
