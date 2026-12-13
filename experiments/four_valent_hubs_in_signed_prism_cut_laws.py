"""Recover cubic stars and four-valent hubs from measured indicator masks."""

from collections import defaultdict
from itertools import combinations

from binary_column_base_packing import set_bits
from ferromagnetic_indicator_cuts_on_the_measured_sat_prism import verify_frame
from information_bases_on_surviving_measured_prism_shores import InformationShore
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from signed_cubic_cuts_of_the_measured_sat_prism import (
    CubicShore, SignedCubicReference, circuits, connected_after,
)


def small_cuts(columns):
    dual = [0]*len(columns)
    for j,row in enumerate(circuits(columns)):
        for i in set_bits(row):
            dual[i] |= 1<<j
    single = defaultdict(list)
    pairs = defaultdict(list)
    for i,c in enumerate(dual):
        single[c].append(i)
    for i,j in combinations(range(len(columns)),2):
        pairs[dual[i]^dual[j]].append((i,j))
    for key,entries in pairs.items():
        for i,j in entries:
            for k in single.get(key,()):
                if j<k:
                    yield (i,j,k)
            for k,l in entries:
                if j<k:
                    yield (i,j,k,l)


def hub_frame(columns,h):
    """Nonseparating graphic cocircuits, with every dependency verified."""
    stars,discarded = [],[]
    for row in small_cuts(columns):
        (stars if connected_after(columns,row) else discarded).append(row)
    names = [[] for _ in columns]
    for v,row in enumerate(stars):
        for i in row:
            names[i].append(v)
    if any(len(e)!=2 for e in names):
        raise ValueError("failed to recover both ends of every label")
    edges = tuple(tuple(e) for e in names)
    if len(set(edges))!=len(edges):
        raise ValueError("parallel recovered edges")
    basis,inverse = verify_frame(columns,h,edges)
    return stars,discarded,edges,basis,inverse


def fixed_elimination(stars,edges):
    """Ensure every hub loses all four neighbors, including on every prefix."""
    neighbors = [set() for _ in stars]
    for u,v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    marked = {u for v,row in enumerate(stars) if len(row)==4 for u in neighbors[v]}
    if any(len(stars[v])!=3 or marked & neighbors[v] for v in marked):
        raise ValueError("the degree-four neighborhoods do not form independent low sites")
    for v,row in enumerate(stars):
        if len(row)==3 and not (neighbors[v] & marked):
            marked.add(v)
    return tuple(sorted(marked))


class HubShore(CubicShore):
    def __init__(self,law,old,logical):
        InformationShore.__init__(self,law,old,logical)
        if any(w!=1 for _,_,w in self.costs):
            raise ValueError("require unit net factors")
        columns = [m for m,_,_ in self.costs]
        self.stars,self.discarded,self.edges,self.forest,self.inverse = hub_frame(columns,self.h)
        self.vertices = tuple(range(len(self.stars)))
        self.eliminate = fixed_elimination(self.stars,self.edges)
        self.factors = tuple((u,v,b) for (u,v),(_,b,_) in zip(self.edges,self.costs,strict=True))
        self.constant = self.scale<<self.h


class SignedHubReference(SignedCubicReference):
    shore_type = HubShore


def signed_hub_pair(printed,pins,observations,query,rng):
    return SignedHubReference(NumberedCyclicSAT(printed),pins,observations).draw_pair(query,rng)
