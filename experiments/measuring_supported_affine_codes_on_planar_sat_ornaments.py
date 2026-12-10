"""Compile a three-dimensional matching instance into measured parities of one numbered planar SAT prism."""

from dataclasses import dataclass
from itertools import chain

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices


def physical_spin_check(case, logical_sites, value):
    """Convert the producer's desired logical XOR into physical Boolean names and a target."""
    names = set()
    for vertex in logical_sites:
        value ^= case.offsets[vertex]
        for position in indices(case.masks[vertex]):
            signed = case.native.mapping[case.native.sites[position]]
            site = abs(signed)
            if site in names:
                names.remove(site)
            else:
                names.add(site)
            value ^= 1 ^ int(signed < 0)
    return tuple(sorted(names)), value


@dataclass
class MeasuredMatching:
    graph: nx.Graph
    features: tuple
    equations: tuple
    triples: tuple
    size: int

    def physical(self, case):
        return tuple(physical_spin_check(case, chain.from_iterable(self.features[j] for j in support), target)
                     for support, target in self.equations)

    def read(self, case, physical_word):
        bits = []
        for sites in self.features:
            names, offset = physical_spin_check(case, sites, 0)
            bits.append((offset + sum(physical_word[v] for v in names)) % 2)
        return tuple(bits)

    def valid(self, features):
        return all(sum(features[i] for i in scope)%2 == bit for scope, bit in self.equations)

    @property
    def weighted(self):
        return len(self.triples)+3*self.size


def compile_matching(size, triples, prism_side=None):
    triples = tuple(tuple(t) for t in triples)
    if size < 1 or any(len(t) != 3 or any(not i*size <= v < (i+1)*size for i,v in enumerate(t))
                       for t in triples):
        raise ValueError("expected one member of each of three consecutive equal-sized shores")
    weighted = len(triples)+3*size
    count = weighted
    constraints = []
    for v in range(3*size):
        items = [i for i,triple in enumerate(triples) if v in triple] + [len(triples)+v]
        while len(items) > 3:
            constraints.append(((items[0],items[1],count),0))
            items = [count,*items[2:]]
            count += 1
        constraints.append((tuple(items),1))
    side = 2*max(2,(count+5)//6) if prism_side is None else prism_side
    if side < 4 or side%2 or 3*side < count:
        raise ValueError("the even cubic prism is too small for these features")
    graph = nx.convert_node_labels_to_integers(nx.circular_ladder_graph(side),ordering="sorted")
    features = []
    for column in range(count):
        first = len(graph)+12*column
        # Twin disagreement adds exactly one. The two attachment bits have a free parity at minimum.
        offsets = (3,4) if column < weighted else (2,7)
        features.append(tuple(first+j for j in offsets))
    return MeasuredMatching(graph,tuple(features),tuple(constraints),triples,size)
