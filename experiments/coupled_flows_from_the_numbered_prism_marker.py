"""Recover a weighted selector problem from the numbered double-split service labels.

The physical receiver supplies triples, marker and tap inversion. No graph,
selector names, private blocks, equations or vertex order are provided.
"""

from collections import defaultdict
from itertools import product
from math import prod

import networkx as nx

from intersecting_signed_attachments_on_the_same_three_guard_selectors import (
    equations, parts, require, support)
from signed_gate_recovery_for_qhorn_prism_markers import SignedGuard


def cube(names):
    for bits in product(range(2),repeat=len(names)):
        yield dict(zip(names,bits,strict=True))


def satisfied(rows,word):
    return all(any(word[abs(t)]==(t>0) for t in row) for row in rows)


class Interior:
    """Exact incidence component, with all private words at each signed boundary."""
    def __init__(self,bag,selectors):
        scope = support(bag)
        self.ends = tuple(sorted(scope & selectors))
        self.private = tuple(sorted(scope - selectors))
        require(len(self.ends)==3 and len(self.private)==9,"unexpected private cell")
        local = [c for c in bag if not (support([c])&selectors)]
        contact = [c for c in bag if support([c])&selectors]
        inside = [w for w in cube(self.private) if satisfied(local,w)]
        self.table = {}
        for b in cube(self.ends):
            self.table[tuple(b.values())] = tuple(
                tuple(w.values()) for w in inside if satisfied(contact,w|b))

    def choices(self,word):
        return self.table[tuple(word[x] for x in self.ends)]


class GuardTables:
    """Keep multiplicities even when intersecting several pieces on one triple."""
    def __init__(self,rec):
        self.guard = g = SignedGuard(rec,allow_rail_first=True)
        self._read(g.clauses)
        require(self.n==g.n,"unused guard input")

    @classmethod
    def from_clauses(cls,rows):
        reader = cls.__new__(cls)
        reader.guard = None
        reader._read(tuple(rows))
        return reader

    def _read(self,rows):
        self.clauses = rows
        names = support(rows)
        self.n = len(names)
        require(names==set(range(1,self.n+1)),"need all primary sites")
        boundary = support(c for c in rows if len(c)<=2)
        binary,bags = parts(rows,boundary)
        self.pieces = [Interior(b,boundary) for b in bags]
        public = {x for b in self.pieces for x in b.ends}
        self.public = tuple(sorted(public))
        aux = sorted(boundary-public)
        require(len(aux)==4,"wrong helper count")
        short = [row for row in binary if support([row])&set(aux)]
        # Identify the unique helper tuple by conditions confined to helpers.
        alone = [r for r in short if support([r])<=set(aux)]
        self.fixed, = (a for a in cube(aux) if satisfied(alone,a))
        require(satisfied(short,{x:self.fixed.get(x,-1) for x in boundary}),
                "a helper condition survives")
        self.binary = tuple(c for c in binary if not (support([c])&set(aux)))
        self.by_scope = defaultdict(list)
        for b in self.pieces:
            self.by_scope[b.ends].append(b)
        self.groups = {}
        for ends,blocks in self.by_scope.items():
            self.groups[ends] = {tuple(w.values()):prod(len(b.choices(w)) for b in blocks)
                                 for w in cube(ends) if all(b.choices(w) for b in blocks)}
        self.rows = [eq for ends,group in self.groups.items()
                     for eq in equations(ends,set(group))]

    def weight(self,word):
        if not satisfied(self.binary,word):
            return 0
        return prod(len(b.choices(word)) for b in self.pieces)

    def complete(self,word,index=0):
        """Full signed primary assignment of the stated mixed-radix index."""
        require(set(word)==set(self.public) and set(word.values())<={0,1},
                "bad selector names")
        require(0<=index<self.weight(word),"no such primary word")
        out = self.fixed|word
        for b in self.pieces:
            choices = b.choices(word)
            index,k = divmod(index,len(choices))
            out.update(zip(b.private,choices[k],strict=True))
        require(not index and satisfied(self.clauses,out),"private lift failed")
        return tuple(out[x] for x in range(1,self.n+1))

    def numbered(self,bits):
        """Recover the full set of selected service labels and rescore all three shores."""
        g = self.guard
        require(g is not None,"no numbered image")
        if bits is None:
            chosen = g.default
        else:
            require(len(bits)==g.n and set(bits)<={0,1},"bad guard word")
            # Propagate all exact-one gates locally, including the duplicated zero.
            rows = g.rows
            at = defaultdict(list)
            for j,row in enumerate(rows):
                for x in set(row):
                    at[x].append(j)
            work = [(g.mark,1^g.inverted),(g.zero,0),*zip(g.primary,bits)]
            pins = {}
            while work:
                x,b = work.pop()
                if x in pins:
                    require(pins[x]==b,"contradictory rail")
                    continue
                pins[x] = b
                for j in at[x]:
                    c = rows[j]
                    free = [y for y in c if y not in pins]
                    rem = 1-sum(pins.get(y,0) for y in c)
                    require(0<=rem<=len(free),"guard conflict")
                    if rem==0 or len(free)==1:
                        work.extend((y,rem) for y in free)
            require(pins.keys()==g.names,"unfinished gate")
            chosen = {x for x,b in pins.items() if b}
        selected = g.lift(chosen)
        require(((g.marker in selected)^g.inverted)==int(bits is not None),"wrong tap")
        require(3*len(selected)==len(g.triples) and all(
            len({g.triples[j][k] for j in selected})==len(selected) for k in range(3)),
            "failed service labels")
        return selected



class CoupledGuard(GuardTables):
    """Recognize paired even flows and invert a 1,2,3 edge coloring."""
    def _read(self,rows):
        super()._read(rows)
        even = {w:55902 for w in product(range(2),repeat=3) if sum(w)%2==0}
        graph = nx.Graph()
        at = defaultdict(list)
        for ends,weights in self.groups.items():
            require(weights==even,"unexpected parity weights")
            a,b,c = ends
            graph.add_edges_from(((a,b),(b,c)))
            for x in ends:
                at[x].append(ends)
        require(all(len(t)==2 for t in at.values()),"need two ends")
        left,right = sorted(nx.connected_components(graph),key=min)
        mates = {}
        for clause in self.binary:
            x,y = clause
            if x in right:
                x,y = y,x
            require(x in left and y in right and x not in mates and y not in mates,
                    "bad nonzero pair")
            mates.update({x:y,y:x})
        require(mates.keys()==set(graph),"missing nonzero pair")
        layer = sorted(t for t in self.groups if t[0] in left)
        ids = {t:i for i,t in enumerate(layer)}
        require({tuple(sorted(mates[x] for x in t)) for t in layer}
                ==set(self.groups)-set(layer),"layers disagree")
        mapping = {tuple(sorted(ids[t] for t in at[x])):(x,mates[x]) for x in left}
        require(len(mapping)==len(left),"parallel edges")
        self.edges = tuple(sorted(mapping))
        self.graph = nx.Graph()
        self.graph.add_nodes_from(range(len(ids)))
        self.graph.add_edges_from(self.edges)
        self.selectors = tuple(mapping[e] for e in self.edges)
        self.unit = 55902**len(self.groups)

    def lift(self,colors,index=0):
        """One color per sorted edge. Bit zero is assigned to the first layer."""
        require(len(colors)==len(self.edges) and set(colors)<={1,2,3},"bad colors")
        word = {x:(c>>k)&1 for pair,c in zip(self.selectors,colors,strict=True)
                for k,x in enumerate(pair)}
        return self.complete(word,index)

    def selection(self,colors,index=0):
        return self.numbered(None if colors is None else self.lift(colors,index))
