"""A unit root comparison with at most seven distinct contacts per routed flag.

No parallel contact is needed, including at a source leaf. The materializer
expands every copy; the separately checked interval calculation need not.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil
from random import Random
from types import SimpleNamespace

import networkx as nx

from bipartite_counts_from_two_ground_shores_of_a_measured_prism import numbered
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


@dataclass(frozen=True)
class Comb:
    """Side C4 counts on the spine, followed by a terminal C4."""
    sides: tuple

    @property
    def ratio(self):
        w = F(2,5)
        for j in reversed(self.sides):
            w = F(5,7)**j/(1+w)
        return w

    @property
    def size(self):
        return 4+len(self.sides)+4*sum(self.sides)

    def add(self,g):
        def square():
            n = len(g)
            nx.add_cycle(g,range(n,n+4))
            return n
        r = square()
        for j in reversed(self.sides):
            v = len(g)
            g.add_edge(v,r)
            for _ in range(j):
                g.add_edge(v,square())
            r = v
        return r


def tune(target,tolerance):
    """Each inverse is exact. The final unchosen ratio costs at most the contraction."""
    lo,hi = F(1,9),F(8,9)
    x = F(target)
    if not lo<=x<=hi or tolerance<=0:
        raise ValueError("out of range for the unit comb")
    bound = F(1)
    sides = []
    while bound>tolerance:
        j,y = next((j,z) for j in range(6) if lo<=(z:=F(5,7)**j/x-1)<=hi)
        sides.append(j)
        x = y
        bound *= F(81,100)
    c = Comb(tuple(sides))
    assert abs(c.ratio-target)<=tolerance
    return c


def center(tolerance):
    """Unique positive zero of x(1+x)^6-1."""
    if tolerance<=0:
        raise ValueError("positive tolerance needed")
    lo,hi = F(255,1000),F(256,1000)
    while hi-lo>tolerance:
        mid = (lo+hi)/2
        if mid*(1+mid)**6<1:
            lo = mid
        else:
            hi = mid
    return (lo+hi)/2


def checked(g,lo,hi):
    return (g and not g.is_multigraph() and not g.is_directed()
            and not nx.number_of_selfloops(g) and nx.is_connected(g)
            and all(lo<=d<=hi for _,d in g.degree()))


@dataclass
class Source:
    graph: nx.Graph
    root: int
    # None measures vacancy directly. Otherwise a new child's occupation
    # divided by this conditional occupation measures the original vacancy.
    conditional: F|None

    def decode(self,vacancy):
        if self.conditional is not None:
            vacancy = (1-vacancy)/self.conditional
        return max(F(1,2),min(F(1),vacancy))


def source(h,vertex,precision):
    """Retain a connected component of at least three original vertices."""
    if not checked(h,1,6) or vertex not in h or h.degree(vertex)<2 or not 0<precision<=1:
        raise ValueError("need a nonleaf in a simple connected degree-six graph")
    core = [x for x in h if h.degree(x)>=2]
    ids = {x:i for i,x in enumerate(core)}
    g = nx.relabel_nodes(h.subgraph(core),ids,copy=True)
    root,conditional = ids[vertex],None
    eta = F(precision)/(128*len(h))
    for x in core:
        p = sum(h.degree(y)==1 for y in h[x])
        if not p:
            continue
        for i,target in enumerate([F(4,5)]*p+[F(10,9)**p-1]):
            c = tune(target,eta)
            r = c.add(g)
            g.add_edge(ids[x],r)
            if x==vertex and not i:
                root = r
                conditional = c.ratio/(1+c.ratio)
                assert conditional>F(1,3) and c.sides[0]==0
    assert checked(g,2,7) and g.degree(root)<=6
    return Source(g,root,conditional)


@dataclass
class Comparison:
    source: Source
    comb: Comb
    levels: int

    def size(self):
        units = 6**self.levels
        # One parent-to-child link per nonroot. The two roots are then joined.
        leaves = self.comb.size+len(self.source.graph)
        leaf_edges = (self.comb.size-1+sum(self.comb.sides)+1
                      +self.source.graph.number_of_edges()+1)
        internal = (units-1)//5
        return 2*(units*leaves+internal),2*(units*leaf_edges+6*internal)+1

    def contacts(self):
        """Explicit expansion with two independent trees and the tested edge first."""
        g = nx.Graph()
        def emit(level):
            if level:
                v = len(g)
                g.add_node(v)
                for _ in range(6):
                    g.add_edge(v,emit(level-1))
                return v
            i = self.comb.add(g)
            n = len(g)
            g.add_edges_from((n+a,n+b) for a,b in self.source.graph.edges)
            g.add_edge(i,n+self.source.root)
            return i
        a,b = emit(self.levels),emit(self.levels)
        edges = ((a,b),*g.edges())
        g.add_edge(a,b)
        assert checked(g,2,7) and self.size()==(len(g),len(edges))
        return edges

    def program(self,inverted=True):
        return unit_contacts(self.contacts(),inverted=inverted).program


def compare(s,z,tau):
    """Compare vacancy at s.root with z to slack tau."""
    if not F(1,2)<=z<=1 or not 0<tau<=F(1,8):
        raise ValueError("invalid vacancy comparison")
    c = tune(center(tau/64)/z,tau/32)
    assert c.sides[0]<=3
    d = 0
    separation = tau/8
    while separation<=F(1,200):
        separation *= F(6,5)**2
        d += 2
    return Comparison(s,c,d+30)


def physical(prepared,decorated=False,inverted=True):
    """Reference adapter for a sampler of the received physical XOR."""
    def ask(job,trials):
        program = job.program(inverted)
        rows = numbered(SimpleNamespace(job=program.prism()),Random(7816),decorated)
        return sum(prepared(*rows)^int(inverted) for _ in range(trials))
    return ask


def estimate(g,relative,failure,query):
    """query(job,trials) returns the number of membership ones, after undoing inversion."""
    relative,failure = map(F,(relative,failure))
    if (not 0<relative<1 or not 0<failure<1 or g.is_directed() or g.is_multigraph()
            or nx.number_of_selfloops(g) or any(d>6 for _,d in g.degree())):
        raise ValueError("need a simple graph of maximum degree six and valid errors")
    if not g:
        return F(1)
    w = relative/(16*len(g))
    tau = w/8
    depth = ceil(1/tau).bit_length()
    trials = 1152*ceil(len(g)*depth/failure).bit_length()
    remaining = g.copy()
    result = F(1)
    while remaining:
        v = next((u for u in remaining if remaining.degree(u)>=2),None)
        if v is None:
            m = remaining.number_of_edges()
            return result*3**m*2**(len(remaining)-2*m)
        h = remaining.subgraph(nx.node_connected_component(remaining,v))
        s = source(h,v,w)
        lo,hi = F(1,2),F(1)
        while hi-lo>tau:
            mid = (lo+hi)/2
            count = query(compare(s,mid,tau),trials)
            if 3*count>=2*trials:
                hi = mid
            else:
                lo = mid
        result /= s.decode((lo+hi)/2)
        remaining.remove_node(v)
    return result
