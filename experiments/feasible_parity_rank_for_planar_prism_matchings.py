"""Exact rank from attained matching labels on the acquired planar prism graph."""

from dataclasses import dataclass
from functools import partial

import networkx as nx

from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, ReceivedMatchingReference
from planar_matchings_with_parities_on_reused_prism_ports import (
    PlaneMatchingReference, PlaneShore, SignedPlane, edge, reduce_equations, unconditioned_ports,
)
from signed_prism_ports_as_general_perfect_matchings import feasible, recovered_rows


def eligible_graph(graph):
    """Keep exactly the edges contained in some perfect matching."""
    live = set(graph)
    allowed = graph.copy()
    for a,b in graph.edges:
        if not feasible(graph.subgraph(live-{a,b})):
            allowed.remove_edge(a,b)
    return allowed


def mark(mate,labels):
    answer = 0
    for i,j in mate.items():
        if i < j:
            answer ^= labels[i,j]
    return answer


def parity(x):
    return x.bit_count()%2


@dataclass(frozen=True)
class AffineMarks:
    origin: int
    pivots: tuple
    directions: tuple
    constants: tuple

    def contains(self,value):
        return (0<=value<1<<(len(self.pivots)+len(self.constants))
                and all(not parity((value^self.origin)&m) for m in self.constants))

    def project(self,value):
        return sum(((value>>j)&1)<<i for i,j in enumerate(self.pivots))


def attained(graph,labels,width):
    """One opposite-parity test for each original coordinate, keeping actual witnesses."""
    matching = nx.max_weight_matching(graph,maxcardinality=True)
    if 2*len(matching)!=len(graph):
        raise EmptyShore("missing perfect matching before applying marks")
    origin = mark(dict(list(matching)+[(v,u) for u,v in matching]),labels)
    pivots,directions,constants = [],[],[]
    for j in range(width):
        mask = 1<<j
        for p,d in reversed(list(zip(pivots,directions,strict=True))):
            mask ^= parity(mask&d)<<p
        target = 1 ^ parity(origin&mask)
        binary = {e:parity(mask&l) for e,l in labels.items()}
        probe = SignedPlane(graph,binary,target,1)
        if probe.count(graph,target):
            d = origin ^ mark(probe.unrank(0),labels)
            # A single opposite-parity matching may also differ at older pivots.
            for p,earlier in zip(pivots,directions,strict=True):
                if (d>>p)&1:
                    d ^= earlier
            if (d & ((1<<(j+1))-1)) != 1<<j:
                raise ArithmeticError("the projected witness has the wrong leading position")
            pivots.append(j)
            directions.append(d)
        else:
            constants.append(mask)
    return AffineMarks(origin,tuple(pivots),tuple(directions),tuple(constants))


def projected_plane(graph,labels,target,hull,limit):
    if not hull.contains(target):
        raise EmptyShore("requested sector outside the affine hull of feasible matching labels")
    rank = len(hull.pivots)
    if type(limit) is not int or limit<0 or rank>limit:
        raise ValueError("attained matching rank exceeds the requested budget")
    return SignedPlane(graph,{e:hull.project(l) for e,l in labels.items()},hull.project(target),rank)


class AttainedShore(PlaneShore):
    def __init__(self,law,old,logical,*,limit=None):
        self.n,self.old = law.n,old
        self.tables,roots,self.constraints = recovered_rows(law,old,logical)
        self.ports,self.constant = unconditioned_ports(self.tables,roots)
        initial = self.ports.graph
        labels,target,self.degree_rank = reduce_equations(initial,self.ports.taps,self.constraints)
        # On a planar graph the projection already ignores every ineligible edge.
        self.graph = initial if nx.check_planarity(initial)[0] else eligible_graph(initial)
        labels = {edge(a,b):labels[edge(a,b)] for a,b in self.graph.edges}
        self.hull = attained(self.graph,labels,self.degree_rank)
        if limit is None:
            limit = max(1,(len(initial)+len(self.tables)).bit_length())
        self.signed = projected_plane(self.graph,labels,target,self.hull,limit)
        self.count = self.signed.count(self.graph,self.signed.target)
        if not self.count:
            raise EmptyShore("target lies in an empty cell inside the affine hull")


class AttainedReference(PlaneMatchingReference):
    def __init__(self,reader,pins,observations,*,weight=None,limit=None):
        self.native = reader.native
        self.observations = tuple(observations)
        self.shore_type = partial(AttainedShore,limit=limit)
        ReceivedMatchingReference.__init__(self,reader,pins,self.observations,weight=weight)
        self.g = sum(sh.mass() for sh in self.shores)


def sample_attained_pair(printed,pins,observations,query,rng,*,limit=None):
    model = AttainedReference(NumberedCyclicSAT(printed),pins,observations,limit=limit)
    if model.fiber.logical_count*model.law.q > model.g:
        raise ValueError("the registered two-trial bound does not hold")
    return model.draw_pair(query,rng)
