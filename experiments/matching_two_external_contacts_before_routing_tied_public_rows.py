"""A third incidence can be paid in a flexible component of the actual graph."""
from collections import defaultdict

import networkx as nx

from paired_endpoints_at_two_public_charge_targets import PairedEnds
from signed_token_destinations_with_separate_field_supports import Selector,check


class Port:
    """A candidate ordinary component obtained after removing all the ties."""
    def __init__(self,model,vertices,entry):
        self.n=model.n
        self.k=len(entry)
        self.vertices=vertices
        self.entry=entry
        self.ordinary=nx.Graph()
        self.ordinary.add_nodes_from(sorted(vertices))
        self.exterior=nx.Graph()
        self.exterior.add_nodes_from(
            x for i in range(self.n) for x in (i,~i)
            if x not in vertices and x not in entry)
        self.arms=defaultdict(dict)
        for key,(a,b) in model.edges.items():
            if a in entry:
                self.arms[a][~b]=key
            elif a in vertices:
                check(~b in vertices)
                self.ordinary.add_edge(a,~b,keys=(key,))
            else:
                check(~b not in vertices)
                self.exterior.add_edge(a,~b,keys=(key,),row=None)
        for a in sorted(entry):
            v,w=sorted(set(self.arms[a])-{entry[a]})
            if not self.exterior.has_edge(v,w):
                self.exterior.add_edge(v,w,keys=tuple(self.arms[a].values()),row=a)
        check(sum(1 if x<0 else -1 for x in vertices)*3==self.k)

    def inside(self,taken):
        """An arbitrary set of tied rows is checked against actual port names."""
        if len(taken)*3!=self.k:
            return None
        g=self.ordinary.copy()
        g.remove_nodes_from(self.entry[x] for x in taken)
        m=nx.max_weight_matching(g,maxcardinality=True)
        if 2*len(m)!=len(g):
            return None
        return {g[a][b]["keys"][0] for a,b in m}

    def first(self):
        """Return a checked active set or no answer on this component."""
        g=self.exterior
        m=nx.max_weight_matching(g,maxcardinality=True)
        self.matched=len(m)
        self.size=len(g)
        if 2*len(m)!=len(g):
            self.status="exterior"
            return None
        self.taken={g[a][b]["row"] for a,b in m if g[a][b]["row"] is not None}
        check(len(self.taken)*3==self.k)
        more=self.inside(self.taken)
        if more is None:
            self.status="interior"
            return None
        self.status="complete"
        return more | {key for a,b in m for key in g[a][b]["keys"]}


def ports(model):
    """At most three candidates since each must meet the first tie."""
    tied=model.all_or_none
    graph=nx.Graph()
    graph.add_nodes_from(~i for i in range(model.n))
    arms=defaultdict(set)
    for x,y in model.edges.values():
        if x in tied:
            arms[x].add(~y)
        else:
            graph.add_edge(x,~y)
    if not tied:
        return
    for vs in nx.connected_components(graph):
        if all(len(arms[x]&vs)==1 for x in tied):
            entry={x:next(iter(arms[x]&vs)) for x in tied}
            if len(set(entry.values()))==len(tied):
                yield Port(model,vs,entry)


def direct(model,trace=None):
    """Try every recognized port. No old subset enumeration on failures."""
    if not model.all_or_none:
        return model.word()
    for component in ports(model):
        take=component.first()
        if trace is not None:
            trace.append(component)
        if take is not None:
            return model.lift(take)
    return None


def public(clauses):
    try:
        return direct(PairedEnds(clauses))
    except (AssertionError,KeyError,IndexError,ValueError,StopIteration):
        return None


def paired(clauses):
    rows=tuple(map(tuple,clauses))
    w=public(rows)
    if w is not None:
        return tuple(Selector(w,rows,sign) for sign in (0,1))
