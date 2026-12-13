"""Read one self-opposite contact in each triangle, with at most one remaining successor."""
from collections import defaultdict
from fractions import Fraction as F

import networkx as nx

from permuted_singletons_on_cycles_of_paired_prism_contacts import (
    CycleContacts, ReceivedCycles, Split, bitset)
from seven_or_eight_matched_layers_at_a_prism_edge import edge_interval
from the_error_threshold_at_seven_contacts_per_prism_flag import interval, precision, radius
from two_route_marker_odds_without_counting_prism_completions import MarkerBounds


def moving(sigma):
    """Put the fixed flag first in each group, alternating the two live positions."""
    def label(i):
        return 3*(i//2)+1+i%2

    if len(sigma)%2 or any(i//2==j//2 for i,j in enumerate(sigma)):
        raise ValueError("moving contacts must join different triangles")
    full = list(range(len(sigma)//2*3))
    for i,j in enumerate(sigma):
        full[label(i)] = label(j)
    return CycleContacts.triangle_system(full)


def switched(enable):
    return moving((3,2,5,4,1,0) if enable else (4,2,5,1,3,0))


def vacancy_probe(h,inverted=False):
    """Mark the silent rotation at the fixed flag, or negate its singleton."""
    out = []
    for k in range(3):
        groups = defaultdict(list)
        for i,t in enumerate(h.triples):
            groups[t[k]].append(i)
        names = sorted(groups)
        if not k:
            names.remove(3*h.n)
            names.insert(0,3*h.n)
        for x in names:
            out.append(tuple(i+1 for i in sorted(groups[x],
                key=lambda i:(i%9 not in (0,4,8),i))))
    assert out[0]==tuple(range(9*h.n+1,9*h.n+4))
    return Split(out,inverted=inverted,by_color=True)

def orbits(p):
    if set(p)!=set(p.values()):
        raise ValueError("a permutation is required")
    seen = {}
    for i in p:
        j = i
        while j not in seen:
            seen[j] = i
            j = p[j]
    return seen


def encode(edges,*,one_cycle=True):
    """Edges are ordered. The first edge supplies the silent tap.

    The original index of every dart is kept when adding parallel edges.
    """
    incident = defaultdict(list)
    edges = tuple(edges)
    for k,(u,v) in enumerate(edges):
        if u==v:
            raise ValueError("cannot encode a loop as an ordinary exclusion")
        incident[u].append(2*k)
        incident[v].append(2*k+1)
    if not edges or min(map(len,incident.values()))<2 or not nx.is_connected(nx.Graph(edges)):
        raise ValueError("need a connected graph with minimum degree two")
    p = {}
    for row in incident.values():
        for a,b in zip(row,row[1:]+row[:1]):
            p[a] = b^1
    if one_cycle:
        # Join two cycles by repeating the shared exclusion once.
        while True:
            faces = orbits(p)
            a = next((u for u in range(0,len(p),2) if faces[u]!=faces[u+1]),None)
            if a is None:
                assert len(set(faces.values()))==1
                break
            assert a<2*len(edges)
            b = a+1
            x,y = len(p),len(p)+1
            p[a],p[b],p[x],p[y] = y,x,p[a],p[b]
    return moving(tuple(p[i] for i in range(len(p))))


class EffectiveGraph(ReceivedCycles):
    """The input is indexed labelled triples plus the index of one marked triple."""

    def __init__(self,triples,marker):
        super().__init__(triples,marker)
        conflicts = nx.Graph(list(self.require.values()))
        parent = {}
        fixed = set()
        for comp in nx.connected_components(conflicts):
            if len(comp)!=3 or conflicts.subgraph(comp).size()!=3:
                raise ValueError("paired components must be triangles")
            local = [i for i in comp if set(self.require[i])<=comp]
            if len(local)!=1:
                raise ValueError("need one self-opposite flag per triangle")
            fixed.add(local[0])
            parent.update(dict.fromkeys(comp,comp))
        self.fixed = fixed
        self.sigma = {}
        self.tau = {}
        for i,(u,v) in self.require.items():
            opposite, = parent[u]-{u,v}
            self.sigma[i] = opposite
            if i not in fixed:
                self.tau[i], = {u,v}-fixed
        self.routes = len(set(orbits(self.sigma).values()))-len(fixed)
        self.vertex = orbits(self.tau)
        self.raw = g = nx.MultiGraph()
        for i in fixed:
            u,v = (self.vertex[k] for k in self.require[i])
            g.add_edge(u,v,key=i)
        self.blocked = set(nx.nodes_with_selfloops(g))
        self.effective = nx.Graph(g)
        self.effective.remove_nodes_from(self.blocked)
        self.support,self.flip = self.event(*self.mark)

    def event(self,i,kind):
        """Label membership = OR on the support, XOR flip."""
        if kind==2:
            ports = {i} if i not in self.fixed else set()
        elif kind==0 and i not in self.fixed:
            ports = set()
        else:
            ports = set(self.require[i])-self.fixed
        return {self.vertex[p] for p in ports}-self.blocked,kind==1

    def lift(self,vertices):
        if not vertices<=set(self.effective) or self.effective.subgraph(vertices).size():
            raise ValueError("expected an independent set of the effective graph")
        return self.selected({i for i,x in self.vertex.items() if x in vertices})

    def bounds(self):
        """Bounds for the event OR. Convert to label membership before a physical inversion."""
        g = self.effective
        n = len(g)
        ports = self.support
        cells = len(self.cells)
        degree = tuple(g.degree(v) for v in ports)
        lo,hi = F(0),F(1)
        if not ports:
            hi = F(0)
        elif len(ports)==1:
            if degree==(0,):
                lo = hi = F(1,2)
            else:
                lo,hi = F(1,2**n),F(1,2)-F(1,2**(n+1))
        elif degree==(1,1):
            lo = hi = F(2,3)
        else:
            delta = max(d for _,d in g.degree())
            if delta<=6:
                lo,hi = edge_interval(g,ports,8)
                assert hi-lo<F(499,1000)
            elif delta==7:
                limit,_ = precision()
                for d in range(32*radius(n)+49):
                    (a,b),_ = interval(g,ports,d)
                    lo,hi = 1-b,1-a
                    if (hi-lo)/2+F(2,1<<(12*cells+12))<=limit:
                        break
            else:
                lo,hi = F(2,2**n),F(2,3)
        if self.flip:
            lo,hi = 1-hi,1-lo
        return MarkerBounds("union",(F(1),)*len(ports),degree,(F(0),F(1)),(lo,hi),cells)


def two_names(model,rng):
    info = EffectiveGraph(model.triples,model.marker).bounds()
    return info.coin(model).draw(rng)
