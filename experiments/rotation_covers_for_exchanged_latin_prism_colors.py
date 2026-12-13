"""Disjoint rotation covers for reciprocal color exchanges on full three-by-three cells."""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product

import networkx as nx

from perfect_matchings_in_received_exact_one_prism_ports import (
    CountPermanent, EmptyShore, MatchComponent, rational_index)


@dataclass(frozen=True)
class Rotation:
    labels: tuple
    wires: frozenset


def recover(triples):
    """Keep the edge indices. The three designated shores may have arbitrary labels."""
    if not triples or any(len(t)!=3 for t in triples):
        raise ValueError("expected triples of row, column, color")
    for i in range(3):
        if set(Counter(t[i] for t in triples).values())!={3}:
            raise ValueError("every row, column and color has degree three")
        if len({(t[i],t[i-1]) for t in triples})!=len(triples):
            raise ValueError("two triples share a pair")
    graph = nx.Graph()
    graph.add_edges_from(((0,x),(1,y)) for x,y,_ in triples)
    owners = {v:k for k,comp in enumerate(nx.connected_components(graph)) for v in comp}
    locations,local = defaultdict(list),defaultdict(list)
    for e,(x,y,c) in enumerate(triples):
        k = owners[0,x]
        local[k].append(e)
        locations[c].append((k,e))
    if any(len(rows)!=9 for rows in local.values()):
        raise ValueError("the designated projection is not a disjoint union of K3,3")
    position = {(x,y):e for e,(x,y,_) in enumerate(triples)}
    paired = {}
    for entries in locations.values():
        k, = (k for k,n in Counter(k for k,_ in entries).items() if n==2)
        # The two remaining occurrences specify the lost position inside its home cell.
        own = [e for i,e in entries if i==k]
        foreign, = [e for i,e in entries if i!=k]
        x, = {triples[e][0] for e in local[k]}-{triples[e][0] for e in own}
        y, = {triples[e][1] for e in local[k]}-{triples[e][1] for e in own}
        lost = position[x,y]
        if lost in paired:
            raise ValueError("two colors require the same missing position")
        paired[lost] = foreign
    if any(paired.get(f)!=e for e,f in paired.items()):
        raise ValueError("a transfer is not a reciprocal exchange")
    home = [triples[paired.get(e,e)][2] for e in range(len(triples))]
    cells,ports = [],{}
    for i in sorted(local):
        edges = local[i]
        # Every home color must occur twice here before undoing the swap.
        if len({home[e] for e in edges})!=3 or sum(e in paired for e in edges)!=3:
            raise ValueError("expected three exported colors")
        xs = list(dict.fromkeys(triples[e][0] for e in edges))
        ys = list(dict.fromkeys(triples[e][1] for e in edges))
        options = []
        for perm in permutations(ys):
            row = tuple(sorted(position[a,b] for a,b in zip(xs,perm,strict=True)))
            transversal = len({home[e] for e in row})==3
            repeated = len({triples[e][2] for e in row})<3
            if repeated==transversal:
                raise ValueError("the local color support is inconsistent")
            if transversal:
                wires = frozenset(min(e,paired[e]) for e in row if e in paired)
                options.append(Rotation(row,wires))
        if len(options)!=3 or sorted(e for x in options for e in x.labels)!=edges:
            raise ValueError("incomplete rotation table")
        cells.append(tuple(options))
    for e,f in paired.items():
        if e<f:
            ports[e] = owners[0,triples[e][0]],owners[0,triples[f][0]]
    return tuple(cells),ports


@dataclass
class Part:
    fixed: tuple
    fill: dict
    matching: MatchComponent

    def draw(self,count,rng):
        edges = list(self.fixed)
        for w in self.matching.draw(count,rng):
            edges.extend(self.fill[w])
        return tuple(sorted(edges))


class RotationCover:
    """One disjoint part per marker bit and choices of cells with nonbijective tags."""
    def __init__(self,triples,marker,*,limit=None):
        self.triples,self.marker = tuple(triples),marker
        if not 0<=marker<len(self.triples):
            raise ValueError("expected a marker edge index")
        self.cells,self.ports = recover(self.triples)
        self.graph = nx.MultiGraph()
        for w,(a,b) in self.ports.items():
            self.graph.add_edge(a,b,key=w)
        self.m = len(self.cells)
        self.branch = tuple(i for i,opts in enumerate(self.cells)
                            if any(len(r.wires)!=1 for r in opts))
        if limit is None:
            limit = self.m.bit_length()
        if len(self.branch)>limit:
            raise ValueError("too many exceptional cells")
        free = set(range(self.m))-set(self.branch)
        if not nx.is_bipartite(self.graph.subgraph(free)):
            raise ValueError("nonbipartite regular part")
        self.regular = {i:{next(iter(x.wires)):x for x in self.cells[i]} for i in free}
        self.location, = (i for i,t in enumerate(self.cells) if any(marker in r.labels for r in t))
        self.parts = (self._parts(0),self._parts(1))

    def _parts(self,b):
        def legal(row):
            return row not in self.cells[self.location] or b==int(self.marker in row.labels)
        out = []
        for selected in product(*([x for x in self.cells[i] if legal(x)] for i in self.branch)):
            fixed = dict(zip(self.branch,selected,strict=True))
            for wire,(i,j) in self.ports.items():
                if i in fixed and j in fixed:
                    if (wire in fixed[i].wires)!=(wire in fixed[j].wires):
                        break
                elif i in fixed or j in fixed:
                    if j in fixed:
                        i,j = j,i
                    if wire in fixed[i].wires:
                        x = self.regular[j][wire]
                        if not legal(x):
                            break
                        fixed[j] = x
            else:
                # A forced regular cell selects only its forcing wire. All other contacts
                # to it are zero. No propagation to a new wire is necessary.
                free = set(self.regular)-fixed.keys()
                graph = nx.Graph()
                graph.add_nodes_from(sorted(free))
                edges,fill = [],{}
                for w,(i,j) in self.ports.items():
                    if i in free and j in free:
                        u,v = self.regular[i][w],self.regular[j][w]
                        if legal(u) and legal(v):
                            graph.add_edge(i,j)
                            edges.append((i,j,w,1))
                            fill[w] = u.labels+v.labels
                try:
                    sub = MatchComponent(graph,edges)
                except EmptyShore:
                    continue
                labels = tuple(e for r in fixed.values() for e in r.labels)
                out.append(Part(labels,fill,sub))
        return tuple(out)

    def counts(self,count):
        return tuple(sum(count(part.matching.matrix) for part in sector) for sector in self.parts)

    def overlap(self,selection,bit=None):
        """Two different branches cannot cover the same selection. Check its support directly."""
        s = set(selection)
        q = 3*self.m
        return int(len(s)==q and all(0<=e<len(self.triples) for e in s)
                   and (bit is None or int(self.marker in s)==bit)
                   and all(len({self.triples[e][j] for e in s})==q for j in range(3)))

    def draw(self,count,rng,bit=None):
        parts = self.parts[0]+self.parts[1] if bit is None else self.parts[bit]
        if not parts:
            raise EmptyShore("no valid selections in the requested sector")
        index = rational_index((count(p.matching.matrix) for p in parts),rng)
        result = parts[index].draw(count,rng)
        if not self.overlap(result,bit):
            raise ArithmeticError("invalid three-shore selection")
        return result

    def counter(self,rng,epsilon=Fraction(1,100),backend=None):
        if not 0<epsilon<1:
            raise ValueError("expected accuracy in (0,1)")
        size = self.m+2*3**len(self.branch)
        return CountPermanent(backend,size,Fraction(epsilon),rng)

    def sample(self,rng,bit=None,**kwargs):
        return self.draw(self.counter(rng,**kwargs),rng,bit)


def draw_named(model,rng,*,limit=None,epsilon=Fraction(1,100),backend=None):
    """Return a named thermal word from a ReceivedJoin, with exact small permanents.

    A rotation table refers to selection of the labelled edge before any inverse
    sign. The signed physical lift supplies the final XOR. Neither sector is fixed.
    """
    table = RotationCover(model.triples,model.marker,limit=limit)
    count = table.counter(rng,epsilon,backend)
    ground = model.unit*sum(table.counts(count))
    if not ground:
        raise EmptyShore("no original ground survives")
    law,fiber = model.law,model.fiber
    tail = fiber.logical_count*law.q
    while True:
        if rational_index((ground,tail),rng)==0:
            return model.lift(table.draw(count,rng),rng)
        w = fiber.uniform_logical(rng)
        gap = law.energy(w)-law.floor
        if gap<0:
            raise ArithmeticError("surviving word below ground")
        if gap and rng.randrange(law.q.denominator**(gap-1))<law.q.numerator**(gap-1):
            return fiber.lift(w,rng)
