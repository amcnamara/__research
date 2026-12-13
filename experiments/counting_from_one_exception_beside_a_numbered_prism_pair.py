"""Count through a single unmarked unit, even if shared between both roots.

The graphs of states below describe copies, not identifications. Only the
additional marked triangle edge, when present, uses the same physical z.
"""
from dataclasses import dataclass,replace
from fractions import Fraction as F
from math import prod

import networkx as nx

from check_one_unattenuated_seven_from_numbered_prism_comparisons import program
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Probe,estimate as insertion,physical,
)


@dataclass(frozen=True)
class Shape:
    shared: bool
    depth: int = 9
    first: int = 14
    wide: int = 32
    odd: int = 5

    def plan(self):
        """Postorder of subtree types, with implicit first row 0 the terminal."""
        assert self.depth%2 and self.depth>0 and self.odd%2 and self.odd>0
        rows = []
        def node(half,kids):
            rows.append((half,kids))
            return len(rows)
        o = node(True,(0,)*self.first)
        for _ in range(self.odd-1):
            o = node(True,(o,)*self.wide)
        e = node(True,(o,)*self.wide)
        w = 0
        for i in range(1,self.depth+1):
            w = node(False,(w,)*3+((e if i%2 else o),)*2)
        x = node(False,(w,)*(2+self.shared)+(o,)*(2-self.shared))
        y = x if self.shared else e
        z = node(False,(e,)*(6+self.shared))
        return rows,(x,y,z)

    def membership(self,x,y,z):
        """Three local odds after removing the central links."""
        return (1+z)/(1+z+x+y+(0 if self.shared else y*z))

    def cut(self):
        # Inward bounds for separated branches. At input small<=.065 and
        # large>=.73, alternate high and low from the order-reversing product.
        s = 10**24
        odds = [(65*s//1000,73*s//100)]
        rows,roots = self.plan()
        for half,kids in rows:
            n = s**(len(kids)+1)//(1+half)
            a = -(-n//prod(s+odds[k][1] for k in kids))
            b = n//prod(s+odds[k][0] for k in kids)
            assert 0<=a<b<=s
            odds.append((a,b))
        x,y,z = [[F(v,s) for v in odds[k]] for k in roots]
        return self.membership(x[1],y[1],z[0]),self.membership(x[0],y[0],z[1])


@dataclass(frozen=True)
class Query:
    source: Probe
    shape: Shape

    def size(self):
        """Total vertices, binary cells, half cells and attached modules."""
        v,e = replace(self.source,connector=0).size()
        sizes = [(v//2,e//2,0,1)]
        rows,roots = self.shape.plan()
        for half,kids in rows:
            n,m,u,t = map(sum,zip(*(sizes[i] for i in kids)))
            sizes.append((n+1,m+len(kids),u+half,t))
        n,m,u,t = map(sum,zip(*(sizes[i] for i in roots)))
        return n,m+2+self.shape.shared,u,t

    def cells(self):
        pair,*ext = replace(self.source,connector=0).contacts()
        g = nx.Graph(ext)
        template = g.subgraph(nx.node_connected_component(g,pair[0]))
        rows,roots = self.shape.plan()
        out = nx.Graph()
        unary = []
        def copy(i):
            if not i:
                m = len(out)
                names = {v:m+j for j,v in enumerate(template)}
                out.add_edges_from((names[v],names[w]) for v,w in template.edges)
                return names[pair[0]]
            half,kids = rows[i-1]
            v = len(out)
            out.add_node(v)
            if half:
                unary.append((v,))
            for k in kids:
                out.add_edge(v,copy(k))
            return v
        x,y,z = map(copy,roots)
        core = [(x,y),(x,z)]
        if self.shape.shared:
            core.append((y,z))
        binary = core+list(out.edges)
        out.add_edges_from(core)
        discounted = {i for i, in unary}
        assert nx.is_connected(out)
        assert all(2<=d<=6 for v,d in out.degree if v!=z and v not in discounted)
        assert all(2<=out.degree(v)<=max(self.shape.first,self.shape.wide)+1
                   for v in discounted)
        assert out.degree(z)==7+2*self.shape.shared and z not in discounted
        assert out.degree(x)==6 and (y in discounted)!=self.shape.shared
        assert (len(out),len(binary),len(unary))==self.size()[:3]
        return tuple(binary+unary)

    def program(self,inverted=True):
        return program(self.cells(),inverted)


def estimate(g,relative,failure,query,*,shared=False):
    """physical(prepared,decorated,inverted) is the numbered callback."""
    shape = Shape(shared)
    low,high = shape.cut()
    assert (high-low)/2-F(1,4)-F(1,1<<20)>F(1,20000)
    mid = (low+high)/2
    def read(old,trials):
        n = 16*trials
        hits = query(Query(old,shape),n)
        return trials if hits>=n*mid else 0
    return insertion(g,relative,failure,read)
