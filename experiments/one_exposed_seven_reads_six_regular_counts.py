"""Reduction from simple six-regular counting with one unattenuated seven.

The callback sees a compact job. Use physical(prepared,decorated,inverted)
to expand it before every distinct comparison and expose only received inputs
to prepared. Full expansion is polynomial with very large constants.
"""
from dataclasses import dataclass,replace
from fractions import Fraction as F
from functools import lru_cache

import networkx as nx

from check_one_unattenuated_seven_from_numbered_prism_comparisons import program
from degree_six_counts_from_prism_flags_four_steps_apart import (
    Probe,estimate as insertion,physical,
)
from periodic_arms_with_four_steps_between_seven_contact_prism_flags import (
    INPUT,parent,ends,
)


def children(b,h,j,both):
    """The two roots share an edge. Each child expands to an independent copy."""
    assert b>=6 and h>0 and 0<=j<=6
    return (5,)*j+(b,)*(6-j), (5,)*5 if both else (b,)*b


@lru_cache(None)
def bounds(b,h,j,both):
    row,mate = children(b,h,j,both)
    pair = {5:INPUT,b:INPUT}
    def price(kids,half):
        l,u = parent(*(pair[k] for k in kids))
        return ((l+1)//2,u//2) if half else (l,u)
    for _ in range(h-1):
        pair = {k:price((k,)*k,k!=5) for k in pair}
    return ends(price(row,False),price(mate,not both))


@dataclass(frozen=True)
class Attachment:
    source: Probe
    b: int
    h: int
    j: int
    both: bool

    def rows(self):
        return children(self.b,self.h,self.j,self.both)

    def size(self):
        """Vertices, binary cells, unary cells, copies of the terminal module."""
        row,mate = self.rows()
        v,e = replace(self.source,connector=0).size()
        leaves = sum(k**(self.h-1) for k in row+mate)
        nodes = [(k**(self.h-1)-1)//(k-1) for k in row+mate]
        inner = 2+sum(nodes)
        unary = int(not self.both)+sum(t for k,t in zip(row+mate,nodes,strict=True) if k!=5)
        assert v%2==0 and e%2==1
        return (inner+(v//2)*leaves,
                inner+leaves-1+(e//2)*leaves,unary,leaves)

    def cells(self):
        # Reuse one terminal module of the earlier two-copy compiler.
        pair,*edges = replace(self.source,connector=0).contacts()
        g = nx.Graph(edges)
        template = g.subgraph(nx.node_connected_component(g,pair[0]))
        out = nx.Graph()
        unary = []

        def tree(kids,depth,half):
            if depth==0:
                m = len(out)
                names = {v:m+i for i,v in enumerate(template)}
                out.add_edges_from((names[u],names[v]) for u,v in template.edges)
                return names[pair[0]]
            here = len(out)
            out.add_node(here)
            if half:
                unary.append((here,))
            for k in kids:
                out.add_edge(here,tree((k,)*k,depth-1,k!=5))
            return here

        row,mate = self.rows()
        x = tree(row,self.h,False)
        y = tree(mate,self.h,not self.both)
        binary = ((x,y),*out.edges)
        out.add_edge(x,y)
        assert nx.is_connected(out) and min(dict(out.degree).values())>=2
        discounted = {v for v, in unary}
        assert {v for v,d in out.degree if d>6 and v not in discounted}=={x}
        assert out.degree(x)==7 and all(out.degree(v)==self.b+1 for v in discounted)
        assert self.size()[:3]==(len(out),len(binary),len(unary))
        return binary+tuple(unary)

    def program(self,inverted=True):
        return program(self.cells(),inverted)


def estimate(g,relative,failure,query,*,both=False):
    """The optional second comparison requires both marked weights to be one."""
    b,h,j = (14,16,2) if both else (12,10,2)
    lo,hi = bounds(b,h,j,both)
    assert h%2==0 and (hi-lo)/2-F(1,4)-F(1,1<<20)>F(1,5000)
    mid = (lo+hi)/2

    def compare(old,trials):
        hits = query(Attachment(old,b,h,j,both),trials)
        # The insertion engine asks on which side of its old cut the answer
        # lies. Map our own cut to those two replies, even on near ties.
        return trials if hits>=trials*mid else 0

    return insertion(g,relative,failure,compare)
