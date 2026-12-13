"""Four occupancy sectors behind a numbered both-absent prism marker.

Rows list disjoint copies. A shared switch has ONE whole subtree, regardless
of whether exactly one or both of its two neighboring hubs are occupied.
"""
from dataclasses import dataclass,replace
from fractions import Fraction as F
from math import prod

import networkx as nx

from check_one_unattenuated_seven_from_numbered_prism_comparisons import program
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Probe,estimate as insertion,physical,
)


def rows(d,a,c,twins=False):
    """Columns marker false/true. d is vacancy of a group of five.
    a is vacancy of one switch bank, c of their union (zero for adjacent hubs).
    """
    one = (2*a*d*d,a*d*d) if twins else (a*(d+d*d),a*d)
    return ((2*d,1),one,one,(2*c*d*d,c*d*d))


def rate(d,a,c,twins=False):
    t = rows(d,a,c,twins)
    return sum(y for x,y in t)/sum(x+y for x,y in t)


@dataclass(frozen=True)
class Arms:
    overlap: int
    count: int = 12
    adjacent: bool = False
    twins: bool = False

    def __post_init__(self):
        assert 2<=self.count and 0<=self.overlap<=self.count
        assert not self.twins or self.overlap==self.count

    def core(self):
        """0,1 marks. 2,3 exceptional units. 4..13 contacts. 14+ switches."""
        edges = [(0,1)]
        for k in (0,1):
            for v in range(4+5*k,9+5*k):
                edges += [(k,v),(k+2,v)]
                if self.twins:
                    edges.append((3-k,v))
            base = 14+k*(self.count-self.overlap)
            edges += [(k+2,v) for v in range(base,base+self.count)]
        if self.adjacent:
            edges.append((2,3))
        return tuple(edges)

    @property
    def switches(self):
        return 2*self.count-self.overlap

    def table(self,v,o):
        d,a = (1+v)**-5,(1+o)**-self.count
        c = 0 if self.adjacent else (1+o)**-self.switches
        return rows(d,a,c,self.twins)


@dataclass(frozen=True)
class Shape:
    arms: Arms
    depth: int = 8
    first: int = 14
    wide: int = 32
    odd: int = 5

    def plan(self):
        """The roots of the ten private subtrees are themselves the contacts."""
        assert self.depth>=0 and not self.depth%2 and self.odd>0 and self.odd%2
        plan = []
        def node(half,kids):
            plan.append((half,kids))
            return len(plan)
        o = node(True,(0,)*self.first)
        for i in range(self.odd-1):
            o = node(True,(o,)*self.wide)
        e = node(True,(o,)*self.wide)
        w = 0
        for i in range(self.depth):
            w = node(False,(w,)*3+((o if i%2 else e),)*2)
        v = node(False,(w,)*3+(e,)*(1-self.arms.twins))
        return plan,(v,o)

    def cut(self):
        """Common inward enclosures, valid at every overlap."""
        assert not self.arms.adjacent and not self.arms.twins
        s = 10**24
        plan,(v,o) = self.plan()
        odds = [(65*s//1000,73*s//100)]
        for half,kids in plan:
            n = s**(len(kids)+1)//(1+half)
            small = -(-n//prod(s+odds[j][1] for j in kids))
            large = n//prod(s+odds[j][0] for j in kids)
            assert 0<=small<large<=s
            odds.append((small,large))
        def p(j):
            d = (1+F(odds[v][j],s))**-5
            a = (1+F(odds[o][j],s))**-self.arms.count
            return rate(d,a,a if j else a*a)
        return p(0),p(1)


@dataclass(frozen=True)
class Query:
    source: Probe
    shape: Shape

    def size(self):
        """Vertices, binary cells, unary cells and terminal modules."""
        v,e = replace(self.source,connector=0).size()
        sizes = [(v//2,e//2,0,1)]
        plan,(personal,switch) = self.shape.plan()
        for half,kids in plan:
            n,m,u,t = map(sum,zip(*(sizes[j] for j in kids)))
            sizes.append((n+1,m+len(kids),u+half,t))
        arms = self.shape.arms
        n,m,u,t = (10*p+arms.switches*q for p,q in zip(sizes[personal],sizes[switch]))
        return n+4,m+len(arms.core()),u,t

    def cells(self):
        pair,*rest = replace(self.source,connector=0).contacts()
        g = nx.Graph(rest)
        template = g.subgraph(nx.node_connected_component(g,pair[0]))
        plan,(personal,switch) = self.shape.plan()
        arms = self.shape.arms
        core = arms.core()
        out = nx.Graph(core)
        unary = []
        def grow(v,i):
            half,kids = plan[i-1]
            if half:
                unary.append((v,))
            for k in kids:
                m = len(out)
                if k:
                    out.add_edge(v,m)
                    grow(m,k)
                else:
                    names = {w:m+j for j,w in enumerate(template)}
                    out.add_edges_from((names[x],names[y]) for x,y in template.edges)
                    out.add_edge(v,names[pair[0]])
        for v in range(4,14):
            grow(v,personal)
        for v in range(14,14+arms.switches):
            grow(v,switch)
        discounted = {v for v, in unary}
        assert nx.is_connected(out)
        assert all(2<=d<=6 for v,d in out.degree if v not in discounted and v not in (2,3))
        assert all(out.degree(v)>=2 for v in discounted)
        assert all(out.degree(v)==arms.count+5+5*arms.twins+arms.adjacent for v in (2,3))
        assert out.degree(0)==out.degree(1)==6
        assert (len(out),out.number_of_edges(),len(unary))==self.size()[:3]
        return ((0,1),)+tuple(e for e in out.edges if e!=(0,1))+tuple(unary)

    def program(self,inverted=True):
        return program(self.cells(),inverted)


def estimate(g,relative,failure,query,*,overlap=12):
    """Use physical(prepared,decorated,inverted) for the receiver callback."""
    shape = Shape(Arms(overlap))
    low,high = shape.cut()
    assert (high-low)/2-F(1,4)-F(1,1<<20)>F(1,20000)
    mid = (low+high)/2
    def read(old,trials):
        n = 16*trials
        hits = query(Query(old,shape),n)
        return trials if hits>=n*mid else 0
    return insertion(g,relative,failure,read)
