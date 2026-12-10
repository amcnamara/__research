"""Compile an arbitrary independent-set law into binary parity measurements on the original SAT prism."""

from dataclasses import dataclass
from itertools import chain, product

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import ROOT_PAIR, TWIN_PAIRS, signed_components
from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference, edge_options
from joining_planar_sat_ground_counts_at_received_cuts import draw_index
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check


@dataclass
class BinaryMeasuredGraph:
    graph: nx.Graph
    prism: nx.Graph
    copies: int
    features: tuple
    checks: tuple
    decoding: tuple
    spare: int
    isolated: int

    def physical(self, case):
        return tuple(physical_spin_check(case, chain.from_iterable(self.features[i] for i in row), rhs)
                     for row, rhs in self.checks)

    def decoder(self, case):
        return tuple(physical_spin_check(case, self.features[i], offset) for i, offset in self.decoding)

    @property
    def ground_factor(self):
        return 4 * 12**self.graph.number_of_edges() * 2**self.isolated * 3**self.spare


def read_vertices(decoder, word):
    return frozenset(i for i, (sites, offset) in enumerate(decoder)
                     if (sum(word[v] for v in sites) + offset) % 2)


def path_equations(signals, vertices):
    """Wire signed occurrences to consecutive equal representatives, retaining one decode tap per vertex."""
    checks, decoding, previous = [], [None]*vertices, [None]*vertices
    for i,(vertex,offset) in enumerate(signals):
        if vertex is None:
            checks.append(((i,),offset))
        else:
            if previous[vertex] is None:
                decoding[vertex] = i,offset
            else:
                j,earlier = previous[vertex]
                checks.append(((j,i),earlier^offset))
            previous[vertex] = i,offset
    if any(tap is None for tap in decoding):
        raise ValueError("an input vertex has no named decode tap")
    return tuple(checks),tuple(decoding)


def compile_independent_sets(graph, copies, prism_side=None):
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph) or not len(graph)
            or set(graph) != set(range(len(graph))) or not isinstance(copies, int) or copies < 0):
        raise ValueError("expected a nonempty numbered simple graph and a nonnegative repetition count")
    isolated = list(nx.isolates(graph))
    needed = 1 + 3*graph.number_of_edges() + 2*len(isolated) + copies*len(graph)
    side = max(4, 2*((needed+5)//6)) if prism_side is None else prism_side
    if side < 4 or side % 2 or 3*side < needed:
        raise ValueError("the supplied even prism is too small")
    prism = nx.circular_ladder_graph(side)
    shore = nx.bipartite.color(prism)
    edges = list(prism.edges())
    features, signals = [], []
    cursor = 0

    def bind(first, pair, signal):
        features.append(tuple(first+p for p in pair))
        signals.append(signal)

    def allocate(twin=None, root=None, *, twin_end=1):
        nonlocal cursor
        first = len(prism) + 12*cursor
        u, _ = edges[cursor]
        if twin is not None:
            bind(first, (3,4) if shore[u] == twin_end else (8,9), twin)
        if root is not None:
            bind(first, ROOT_PAIR, root)
        cursor += 1

    allocate((None,1), (None,1), twin_end=0)
    for u, v in sorted(tuple(sorted(edge)) for edge in graph.edges()):
        allocate((u,0), (v,0), twin_end=1)
        allocate((u,1), twin_end=0)
        allocate(root=(v,1))
    for v in isolated:
        allocate(root=(v,0))
        allocate(root=(v,1))
    for v in graph:
        for _ in range(copies):
            allocate(root=(v,0))
    assert cursor == needed
    checks,decoding = path_equations(signals,len(graph))
    return BinaryMeasuredGraph(graph, prism, copies, tuple(features), checks, decoding,
                               len(edges)-cursor, len(isolated))


class ReceivedJointFeatures:
    """Recover the feature components and all constant-size edge tables from the received equations."""

    def edge_features(self, local):
        pairs = []
        for a,b in (*sorted(TWIN_PAIRS),ROOT_PAIR):
            if local[a] != local[b]:
                raise ValueError("the measurements do not factor through the stated edge parities")
            if local[a]:
                pairs.append((a,b))
        return pairs

    def old_words(self, law):
        return range(1 << law.n)

    def __init__(self, law, columns, target):
        if law.field or len(columns) != law.n + 12*len(law.ends) or any(columns[:law.n]):
            raise ValueError("expected a zero-field prism with interior feature measurements")
        self.law, self.target = law, target
        self.blocks = []
        feature_columns = []
        for j in range(len(law.ends)):
            start = law.n+12*j
            local = columns[start:start+12]
            marker = [0]*12
            addresses = []
            for positions in self.edge_features(local):
                for i in positions:
                    marker[i] = 1 << len(addresses)
                addresses.append(len(feature_columns))
                feature_columns.append(local[positions[0]])
            if any(column and not assigned for column, assigned in zip(local,marker,strict=True)):
                raise ValueError("unexpected measured logical site")
            self.blocks.append((tuple(marker),tuple(addresses)))
        self.groups = signed_components(feature_columns,target)
        self.tables = [tuple(edge_options(0,u,v,marker) for u,v in product((0,1),repeat=2))
                       for marker,_ in self.blocks]


class EnumeratedJointFeatures(ReceivedJointFeatures):
    """Finite reference: enumerate free component phases and old words, retaining all true interior counts."""

    def __init__(self, law, columns, target):
        super().__init__(law, columns, target)
        self.phases = []
        self.grounds = []
        self.floor = None
        old_words = self.old_words(law)
        for choices in product(*[(0,1) if free else (0,) for free,_ in self.groups]):
            values = [0]*sum(len(members) for _, members in self.groups)
            for (_, members), bit in zip(self.groups,choices,strict=True):
                for feature, offset in members:
                    values[feature] = bit^offset
            sectors = tuple(sum(values[f] << i for i,f in enumerate(ids)) for _,ids in self.blocks)
            self.phases.append(sectors)
            prices = [tuple(table[0][s] for table in edge) for edge,s in zip(self.tables,sectors,strict=True)]
            for old in old_words:
                cost, ways = -old.bit_count(), 1
                for (u,v), price in zip(law.ends,prices,strict=True):
                    local_cost, count = price[2*((old >> u)&1) + ((old >> v)&1)]
                    cost += local_cost
                    ways *= count
                if self.floor is None or cost < self.floor:
                    self.floor = cost
                    self.grounds.clear()
                if cost == self.floor:
                    self.grounds.append((len(self.phases)-1,old,ways))
        self.weights = [ways for _,_,ways in self.grounds]

    def measure(self):
        return {self.target:(self.floor,sum(self.weights))}

    def ground_word(self,target,floor,count,rng):
        if self.measure().get(target) != (floor,count):
            raise ValueError("incorrect original ground request")
        phase, old, _ = self.grounds[draw_index(self.weights,rng)]
        word = old
        for j,(u,v) in enumerate(self.law.ends):
            state = 2*((old >> u)&1) + ((old >> v)&1)
            fills = self.tables[j][state][1][self.phases[phase][j]]
            word |= rng.choice(fills) << (self.law.n+12*j)
        return word


class EnumeratedFeatureReference(ConditionalCyclicReference):
    def make_minima(self):
        return EnumeratedJointFeatures(self.law,self.fiber.columns,self.fiber.target)
