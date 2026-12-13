"""Recover unit counts on simple six-regular graphs by insertion.

The sampler interface accepts only a printed instance. For small controls
and size accounting, keep the comparison in its exact factored form.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from math import ceil

import networkx as nx

from periodic_arms_with_four_steps_between_seven_contact_prism_flags import (
    C,H,calibration,children,
)
from unit_degree_seven_at_a_both_absent_prism_rotation import Comb,checked,physical
from unit_independent_sets_with_a_both_absent_prism_marker import unit_contacts


def tune(target,tolerance):
    """At most four side squares. Even the internal spine stays degree six."""
    l,h = F(1,6),F(5,6)
    if not F(285,1000)<=target<=F(572,1000) or tolerance<=0:
        raise ValueError("invalid field or tolerance")
    x,bound = target,F(1)
    sides = []
    while bound>tolerance:
        j,x = next((j,t) for j in range(5) if l<=(t:=F(5,7)**j/x-1)<=h)
        sides.append(j)
        bound *= F(36,49)
    field = Comb(tuple(sides))
    assert abs(field.ratio-target)<=tolerance and (not sides or sides[0]<=2)
    return field


def fixed(tolerance):
    if tolerance<=0:
        raise ValueError("positive precision required")
    a,b = F(285,1000),F(286,1000)
    while b-a>tolerance:
        x = (a+b)/2
        if x*(1+x)**5>1:
            b = x
        else:
            a = x
    return (a+b)/2


@dataclass
class Probe:
    graph: nx.Graph
    root: int
    field: Comb
    amplifier: int
    connector: int = 20

    def size(self):
        layer = Counter((H,C))
        interior = 0
        for i in range(1,self.connector+1):
            interior += sum(layer.values())
            layer = sum((Counter({s:n*k for s,k in Counter(children(i)[t]).items()})
                         for t,n in layer.items()),Counter())
        terminals = sum(layer.values())
        copies = terminals*5**self.amplifier
        interior += (copies-terminals)//4
        # Two disjoint trees plus their marked link. Each terminal is
        # replaced by a comb with one bridged copy of the queried component.
        n = len(self.graph)+self.field.size
        m = self.graph.number_of_edges()+self.field.size+sum(self.field.sides)+1
        return interior+n*copies,interior+copies-1+m*copies

    def contacts(self):
        """Literal expansion. Leaves in different branches never share a port."""
        g = nx.Graph()

        def rec(t,i):
            if i<=self.connector:
                row = children(i)[t]
            elif i<=self.connector+self.amplifier:
                row = (C,)*5
            else:
                r = self.field.add(g)
                n = len(g)
                g.add_edges_from((n+x,n+y) for x,y in self.graph.edges)
                g.add_edge(r,n+self.root)
                return r
            v = len(g)
            g.add_node(v)
            for u in row:
                g.add_edge(v,rec(u,i+1))
            return v

        x,y = rec(H,1),rec(C,1)
        edges = ((x,y),*g.edges)
        g.add_edge(x,y)
        assert checked(g,2,7) and self.size()==(len(g),len(edges))
        return edges

    def program(self,inverted=True):
        return unit_contacts(self.contacts(),inverted=inverted).program


def probe(g,x,z,tau):
    if not F(1,2)<=z<=1 or not 0<tau<=F(1,8) or g.degree(x)>5:
        raise ValueError("need vacancy, accuracy and a free contact")
    component = g.subgraph(nx.node_connected_component(g,x))
    indices = {v:i for i,v in enumerate(component)}
    h = nx.relabel_nodes(component,indices,copy=True)
    if not checked(h,2,6):
        raise ValueError("expected a simple degree-two through degree-six source")
    field = tune(fixed(tau/64)/z,tau/32)
    gap = tau/8
    levels = 0
    while gap<=F(1,200):
        levels += 2
        gap *= F(109,100)**2
    return Probe(h,indices[x],field,levels+80)


def factor(g):
    """Choose a spanning disjoint union of cycles by a balanced orientation."""
    if (g.is_multigraph() or g.is_directed() or nx.number_of_selfloops(g)
            or any(d!=6 for _,d in g.degree)):
        raise ValueError("simple six-regular graph required")
    lifted = nx.Graph()
    for comp in nx.connected_components(g):
        for a,b in nx.eulerian_circuit(g.subgraph(comp)):
            lifted.add_edge((0,a),(1,b))
    # An augmenting path implementation avoids recursion on long matchings.
    source,sink = object(),object()
    flow = nx.DiGraph()
    for a,b in lifted.edges:
        if a[0]:
            a,b = b,a
        flow.add_edge(source,a,capacity=1)
        flow.add_edge(a,b,capacity=1)
        flow.add_edge(b,sink,capacity=1)
    val,f = nx.maximum_flow(flow,source,sink,flow_func=nx.algorithms.flow.edmonds_karp)
    assert val==len(g)
    h = nx.Graph((v,b[1]) for v in g for b,k in f[0,v].items() if k)
    assert set(h)==set(g) and all(d==2 for _,d in h.degree)
    return h


def square(h,v):
    marked = h.copy()
    a,b,c,d = (object() for _ in range(4))
    nx.add_cycle(marked,[a,b,c,d])
    marked.add_edge(v,a)
    return marked


def cycle(k):
    a,b = 2,1
    for _ in range(k):
        a,b = b,a+b
    return a


def inserted(q,r,t):
    """Vacancies at u, v and at u after adding a square on v."""
    joint = ((5+2*r)*t-5*q)/2
    return min(F(1),max(F(1,2),q+r-joint))


def estimate(g,eps,delta,query):
    """Invoke query(Probe, trials). Use physical(f) for the full receiver.

    f must draw a physical XOR from the supplied numbered rows, pins,
    measurements and tap with fresh coins on every call.
    """
    eps,delta = F(eps),F(delta)
    if not 0<eps<1 or not 0<delta<1:
        raise ValueError("errors must be strictly between zero and one")
    if not g:
        return F(1)
    h = factor(g)
    z = F(1)
    for comp in nx.connected_components(h):
        z *= cycle(len(comp))
    m = 2*len(g)
    tau = eps/(200*m)
    total = 3*m*ceil(1/tau).bit_length()
    trials = 12500000*ceil(total/delta).bit_length()
    small,large = calibration()
    middle = (small+large)/2

    def read(src,x):
        lo,hi = F(1,2),F(1)
        while hi-lo>tau:
            threshold = (lo+hi)/2
            hits = query(probe(src,x,threshold,tau),trials)
            if hits>=trials*middle:
                hi = threshold
            else:
                lo = threshold
        return (lo+hi)/2

    for u,v in g.edges:
        if not h.has_edge(u,v):
            z *= inserted(read(h,u),read(h,v),read(square(h,v),u))
            h.add_edge(u,v)
    return z
