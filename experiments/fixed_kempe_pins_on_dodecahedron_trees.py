"""Exact pin counts, constructive choices, and two-edge marginals for dodecahedral three-sums."""

from fractions import Fraction
from functools import cache
from math import prod

import networkx as nx

from kempe_reachability_on_pinned_dodecahedron_chains import (
    CELL, EDGES, IN_PORTS, LEFT, edge, local_words)


def star(vertex):
    return tuple(edge(vertex,v) for v in sorted(CELL[vertex]))


@cache
def equal_color_matrix(first,second):
    return tuple(tuple(sum(w[a] == w[b] for w in local_words()) for b in second) for a in first)


class DodecaTree:
    """Each join names a parent, child, two cap sites and an ordering of the child's ports."""

    def __init__(self,count,joins):
        if count < 1:
            raise ValueError("at least one cubic cell is required")
        self.count = count
        self.tree = nx.Graph()
        self.tree.add_nodes_from(range(count))
        self.ports = {}
        self.children = [[] for _ in range(count)]
        self.parent = [None]*count
        caps = [set() for _ in range(count)]
        for p,c,a,b,order in joins:
            if not 0 <= p < c < count or self.parent[c] is not None or sorted(order) != [0,1,2]:
                raise ValueError("each child needs one lower-numbered parent and a port permutation")
            for i,v in ((p,a),(c,b)):
                if v not in CELL or v in caps[i] or set(CELL[v]) & caps[i]:
                    raise ValueError("cap vertices within one cell must be distinct and nonadjacent")
                caps[i].add(v)
            self.children[p].append(c)
            self.parent[c] = p
            self.tree.add_edge(p,c)
            self.ports[p,c] = star(a)
            self.ports[c,p] = tuple(star(b)[i] for i in order)
        if not nx.is_tree(self.tree):
            raise ValueError("the cells must form one tree")
        self.root_star = tuple(edge(LEFT,v) for v in IN_PORTS)
        self.graph = nx.Graph()
        self.parts = [{} for _ in range(count)]
        sites = [(i,v) for i in range(count) for v in sorted(CELL) if v not in caps[i]]
        self.sites = {site:j for j,site in enumerate(sites)}
        for i,part in enumerate(self.parts):
            for a,b in EDGES:
                if a not in caps[i] and b not in caps[i]:
                    part[a,b] = edge(self.sites[i,a],self.sites[i,b])
        for c in range(1,count):
            p = self.parent[c]
            for first,second in zip(self.ports[p,c],self.ports[c,p],strict=True):
                a, = set(first)-caps[p]
                b, = set(second)-caps[c]
                joined = edge(self.sites[p,a],self.sites[c,b])
                self.parts[p][first] = self.parts[c][second] = joined
        self.owner = {}
        for i,part in enumerate(self.parts):
            self.graph.add_edges_from(part.values())
            for old,new in part.items():
                self.owner.setdefault(new,(i,old))

    def incoming(self,cell):
        return self.root_star if cell == 0 else self.ports[cell,self.parent[cell]]

    def lift(self,choices,frame=(0,1,2)):
        if len(choices) != self.count or any(not 0 <= k < 10 for k in choices) or sorted(frame) != [0,1,2]:
            raise ValueError("expected one class per cell and a named initial frame")
        colors = {}
        for cell,k in enumerate(choices):
            word = local_words()[k]
            incoming = self.incoming(cell)
            named = frame if cell == 0 else tuple(colors[self.parts[cell][e]] for e in incoming)
            perm = {word[e]:c for e,c in zip(incoming,named,strict=True)}
            for e,actual in self.parts[cell].items():
                c = perm[word[e]]
                if actual in colors and colors[actual] != c:
                    raise ValueError("inconsistent seam color")
                colors[actual] = c
        return colors

    def messages(self,pins,only=False):
        local_pins = [set() for _ in self.parts]
        for actual in pins:
            cell,e = self.owner[actual]
            local_pins[cell].add(e)
        counts = [[0]*3 for _ in self.parts]
        choices = [[None]*3 for _ in self.parts]
        for cell in reversed(range(self.count)):
            for k,word in enumerate(local_words()):
                for i,p in enumerate(self.incoming(cell)):
                    color = word[p]
                    if any((word[e] == color) != only for e in local_pins[cell]):
                        continue
                    child_indices = tuple(next(j for j,e in enumerate(self.ports[cell,c]) if word[e] == color)
                                          for c in self.children[cell])
                    weight = prod(counts[c][j] for c,j in zip(self.children[cell],child_indices,strict=True))
                    if weight:
                        counts[cell][i] += weight
                        choices[cell][i] = (k,child_indices)
        return counts,choices

    def class_counts(self,pins):
        pins = frozenset(pins)
        single = sum(self.messages(pins)[0][0])
        double = sum(self.messages(pins,only=True)[0][0])
        total = 10**self.count
        return single-double+(0 if pins else total),2*single,total

    def completion(self,pins):
        counts,choices = self.messages(pins)
        start = next((i for i,n in enumerate(counts[0]) if n),None)
        if start is None:
            return None
        indices = [start]*self.count
        keys = []
        for cell,i in enumerate(indices):
            k,subtree = choices[cell][i]
            keys.append(k)
            for c,j in zip(self.children[cell],subtree,strict=True):
                indices[c] = j
        frame = tuple(2 if c == start else start if c == 2 else c for c in range(3))
        return self.lift(keys,frame)

    def coincidence(self,first,second):
        v,e = self.owner[first]
        w,f = self.owner[second]
        path = nx.shortest_path(self.tree,v,w)
        vector = tuple(int(a == e) for a in star(e[0]))
        for t,cell in enumerate(path):
            incoming = self.ports[cell,path[t-1]] if t else star(e[0])
            outgoing = self.ports[cell,path[t+1]] if t+1 < len(path) else star(f[0])
            matrix = equal_color_matrix(incoming,outgoing)
            vector = tuple(sum(a*row[j] for a,row in zip(vector,matrix,strict=True)) for j in range(3))
        return Fraction(vector[star(f[0]).index(f)],10**len(path))
