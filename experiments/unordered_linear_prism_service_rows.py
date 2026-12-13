"""Recover equality classes from unordered linear service rows on a measured prism."""
from collections import Counter, defaultdict
from itertools import combinations
from math import prod

import networkx as nx

from linear_positive_triples_on_a_programmable_prism import linear
from perfect_matchings_in_received_exact_one_prism_ports import MatchComponent, ReceivedMatchingReference
from signed_prism_ports_as_general_perfect_matchings import choices_for, recovered_rows


def contract(rows):
    """Return the pure-row quotient, class map and tag endpoints, retaining repeated slots."""
    incident = defaultdict(list)
    for i,row in enumerate(rows):
        for r in row:
            incident[r].append(i)
    if not rows or not linear(rows) or any(len(entries)!=3 for entries in incident.values()):
        raise ValueError("requires three-use linear service rows")
    by_count = defaultdict(list)
    for i,row in enumerate(rows):
        # Only pairs of intersections at distinct roots give a loose triangle.
        count = sum(not set(rows[j]).isdisjoint(rows[k])
                    for a,b in combinations(row,2)
                    for j in incident[a] if j!=i
                    for k in incident[b] if k!=i)
        by_count[count].append(i)
    if set(by_count)!={0,2,3}:
        raise ValueError("unexpected loose triangles")
    pure = {}
    for i in by_count[0]+by_count[3]:
        for r in rows[i]:
            if r in pure:
                raise ValueError("pure rows overlap")
            pure[r] = i
    if pure.keys()!=incident.keys():
        raise ValueError("a root has no pure row")
    base = set(by_count[0])
    wire,links = {},nx.Graph()
    ends = defaultdict(list)
    for i in by_count[2]:
        x, = (r for r in rows[i] if pure[r] in base)
        wire[i] = x
        for r in rows[i]:
            if r!=x:
                ends[r].append(i)
    eq = nx.Graph()
    for r,(a,b) in ends.items():
        links.add_edge(a,b,tag=r)
    if any(d!=2 for _,d in links.degree):
        raise ValueError("tag edges do not give disjoint cycles")
    local = []
    for cycle in nx.cycle_basis(links):
        if len(cycle)!=6:
            raise ValueError("expected a hexagon")
        colors = [pure[links[a][b]["tag"]] for a,b in zip(cycle,cycle[1:]+cycle[:1])]
        if colors[0]==colors[1] or colors!=colors[:2]*3:
            raise ValueError("expected two alternating tag rows")
        local.append(tuple(wire[u] for u in cycle[:3]))
        for a,b in zip(cycle[:3],cycle[3:]):
            eq.add_edge(wire[a],wire[b])
    groups = {r:min(c) for c in nx.connected_components(eq) for r in c}
    def quotient(row):
        return tuple(sorted(groups[r] for r in row))
    clauses = [quotient(rows[i]) for i in sorted(base)]
    if Counter(clauses)!=Counter(map(quotient,local)):
        raise ValueError("additional hexagon constraints would remain")
    return clauses,groups,{r:(wire[a],wire[b]) for r,(a,b) in ends.items()}


class UnorderedShore:
    """A checked exact-one quotient, with a matching routine if every class is bipartite binary."""
    def __init__(self,law,old,logical):
        self.n,self.old = law.n,old
        self.tables,roots,extra = recovered_rows(law,old,logical)
        if extra:
            raise ValueError("unexpected parity across services")
        sign = {}
        rows = []
        unary = {r:[1,1] for r in roots}
        self.unit = 1
        for t in self.tables:
            if not t.roots:
                self.unit *= len(t.words[()])
            elif len(t.roots)==1:
                for x in (0,1):
                    unary[t.roots[0]][x] *= len(t.words[(x,)])
            else:
                if len(t.roots)!=3 or any(len(v)!=1 for v in t.words.values()):
                    raise ValueError("expected a unit ternary service")
                phase,_ = choices_for(t)
                for r,b in zip(t.roots,phase,strict=True):
                    if sign.setdefault(r,b)!=b:
                        raise ValueError("inconsistent service phase")
                rows.append(t.roots)
        if sign.keys()!=roots or any(a!=b for a,b in unary.values()):
            raise ValueError("missing or biased service variable")
        self.unit *= prod(a for a,_ in unary.values())
        self.sign = sign
        self.clauses,self.groups,self.tags = contract(rows)
        self.component = None
        ends = defaultdict(list)
        for i,row in enumerate(self.clauses):
            for r in row:
                ends[r].append(i)
        if all(len(slots)==2 for slots in ends.values()):
            graph = nx.Graph()
            edges = [(u,v,r,1) for r,(u,v) in ends.items()]
            graph.add_edges_from((u,v) for u,v,_,_ in edges)
            if nx.is_bipartite(graph):
                self.component = MatchComponent(graph,edges)

    def lift(self,chosen,rng):
        selected = set(chosen)
        if any(sum(r in selected for r in row)!=1 for row in self.clauses):
            raise ValueError("invalid contracted assignment")
        x = {r:int(g in selected) for r,g in self.groups.items()}
        x.update({r:int(x[a]==x[b]==0) for r,(a,b) in self.tags.items()})
        w = self.old
        for j,t in enumerate(self.tables):
            key = tuple(x[r]^self.sign[r] for r in t.roots)
            w |= rng.choice(t.words[key])<<(self.n+12*j)
        return w

    def mass(self,count):
        if self.component is None:
            raise ValueError("contracted system is not bipartite matching")
        return self.unit*count(self.component.matrix)

    def draw(self,count,rng):
        if self.component is None:
            raise ValueError("contracted system is not bipartite matching")
        return self.lift(self.component.draw(count,rng),rng)


class UnorderedLinearReference(ReceivedMatchingReference):
    shore_type = UnorderedShore
