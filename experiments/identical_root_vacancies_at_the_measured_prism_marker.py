"""Two constant-sized unit trees. One three-cycle changes their multiplicity only."""

from dataclasses import replace
from functools import partial

import networkx as nx

from connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods import marker
from tuning_the_connected_prism_front_at_one_fixed_back_length import (
    BACK, FRONT, advance, append_tiles, back_mass, calibration, fan, fan_counts, tile_mass,
    two_layers,
)


COMMON = [(0,6),(0,9),(1,2),(1,4),(1,5),(6,7)]
PLAIN = [(0,1),(3,2),(7,8)]
CHANGED = [(0,8),(3,1),(7,2)]
ROOT = 7


def tree(bit):
    if bit not in (0,1):
        raise ValueError("one binary choice per attachment")
    return nx.Graph(COMMON+(CHANGED if bit else PLAIN))


def spine(bits,small=False):
    g,v = marker(1,1) if small else fan(8)
    changes = []
    for bit in bits:
        site = len(g)
        g.add_edge(v,site)
        v = site
        offset = len(g)
        g.add_nodes_from(range(offset,offset+10))
        g.add_edges_from((offset+x,offset+y) for x,y in tree(bit).edges)
        g.add_edge(v,offset+ROOT)
        changes.append([(offset+x,offset+y) for x,y in PLAIN])
    return g,v,changes


def core_total(m,weight,odd=False):
    if not 0<=weight<=m or m<1:
        raise ValueError("invalid layer")
    v,u = (fan_counts(8,b)[odd] for b in (0,1))
    scale = 8**(m-weight)*9**weight
    a,b = advance((v*22,u*17),m-1,(22,17))
    return a*scale,b*scale


def parameters(m):
    if m<432 or m%2:
        raise ValueError("even number of switches at least 432 required")
    core = FRONT+11*m
    t,n = 12*core,73*core
    back = back_mass(n)
    boundary = core_total(m,m//2)
    lo,hi = 0,t
    while hi-lo>1:
        h = (lo+hi)//2
        if tile_mass(t,h,boundary) >= back:
            hi = h
        else:
            lo = h
    return t,n,hi


def capacities(m,t,n,h):
    """Minimal service and source capacities on the genuine seven-layer family."""
    front = n-1+4*(t-h)
    back = n+BACK-1
    T = max(front,back)
    a = n+3*195312+m+2*t+h-1+2*(T-front)
    b = n+BACK+3*39062+2*(T-back)
    S = max(a,b)
    return T,S,30*(3*S-2*n-BACK+4*T)+59


class Palette:
    """The public graph and all potential switches, independently of the queried bits."""

    def __init__(self,m,*,small=False):
        f,v,changes = spine([0]*m,small)
        if small:
            self.front = f
            self.back = calibration(len(f),1)
        else:
            t,n,h = parameters(m)
            self.front = append_tiles(f,v,t,h)
            assert len(self.front)==n
            self.back = calibration(n,attachment=partial(fan,7))
        base = self.base = two_layers(self.front,self.back)
        if not small:
            assert capacities(m,t,n,h)==(base.services,base.sources,30*len(base.checks)+59)
        pos = {}
        start = 2*base.sources-len(self.front)
        for i,(a,b) in enumerate(self.front.edges):
            pos[a,b] = start+2*i+1
            pos[b,a] = start+2*i
        self.cycles = [tuple(pos[e] for e in change) for change in changes]
        assert len({i for cycle in self.cycles for i in cycle})==3*m

    def packet(self,bits):
        rows = list(self.base.checks)
        for x,slots in zip(bits,self.cycles,strict=True):
            if x not in (0,1):
                raise ValueError("binary attachments required")
            if x:
                for i,j in zip(slots,slots[-1:]+slots[:-1],strict=True):
                    a,_,s = self.base.checks[j]
                    rows[i] = a,self.base.checks[i][1],s
        return replace(self.base,checks=tuple(rows))
