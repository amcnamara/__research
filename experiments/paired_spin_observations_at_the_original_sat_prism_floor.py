"""Condition original prism ground words using single logical spins and signed pair measurements."""

import networkx as nx

from conditioned_cyclic_planar_sat_spin_words import ConditionalCyclicReference
from independent_sets_in_binary_measured_planar_sat_prisms import BinaryMeasuredGraph, EnumeratedJointFeatures, path_equations
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber


class GroundMeasuredGraph(BinaryMeasuredGraph):
    @property
    def ground_factor(self):
        return 3**(self.spare+1)


def compile_ground_spins(graph, copies=0, prism_side=None):
    if (graph.is_directed() or graph.is_multigraph() or nx.number_of_selfloops(graph) or not len(graph)
            or set(graph) != set(range(len(graph))) or not isinstance(copies,int) or copies < 0):
        raise ValueError("expected a nonempty numbered simple graph and a nonnegative repetition count")
    isolated = list(nx.isolates(graph))
    used = 1 + graph.number_of_edges() + len(isolated) + copies*len(graph)
    side = max(4,2*((used+5)//6)) if prism_side is None else prism_side
    if not isinstance(side,int) or side < 4 or side%2 or 3*side < used:
        raise ValueError("the supplied even prism is too small")
    prism = nx.circular_ladder_graph(side)
    shore = nx.bipartite.color(prism)
    edges = list(prism.edges())
    # At every mixed-endpoint minimum the first middle spin equals the right old endpoint.
    features = [(len(prism),)]
    signals = [(None,shore[edges[0][1]])]
    cursor = 1

    def allocate(left, right=None):
        nonlocal cursor
        first = len(prism)+12*cursor
        positions = (5,6) if shore[edges[cursor][0]] else (10,11)
        features.append((first+positions[0],))
        signals.append(left)
        if right is not None:
            features.append((first+positions[1],))
            signals.append(right)
        cursor += 1

    for u,v in sorted(tuple(sorted(e)) for e in graph.edges()):
        allocate((u,0),(v,0))
    for v in isolated:
        # Fix the first coordinate to zero. The two possible second coordinates each occur once.
        allocate((None,0),(v,0))
    for v in graph:
        for _ in range(copies):
            # First coordinate zero has two fills and first coordinate one has one.
            allocate((v,1))
    checks,decoding = path_equations(signals,len(graph))
    assert cursor == used
    return GroundMeasuredGraph(graph,prism,copies,tuple(features),checks,decoding,len(edges)-used,len(isolated))


class OriginalGroundCoordinates(EnumeratedJointFeatures):
    def edge_features(self, local):
        return [(i,) for i,column in enumerate(local) if column]

    def old_words(self, law):
        if law.uncut or law.field:
            raise ValueError("the two original zero-field bipartite shores are required")
        return (law.shore, ((1 << law.n)-1)^law.shore)

    def __init__(self, law, columns, target):
        super().__init__(law,columns,target)
        if self.floor != law.floor:
            raise ValueError("the observations exclude every original ground word")


class OriginalFloorReference(ConditionalCyclicReference):
    def make_minima(self):
        return OriginalGroundCoordinates(self.law,self.fiber.columns,self.fiber.target)


def reject_unmeasured_spins(reader, pins, observations, rng, *, weight=None):
    """Exact reference baseline. Test each original logical draw and fill the accepted affine named fiber."""
    base = ConditionalCyclicReference(reader,pins,(),weight=weight)
    fiber = NamedParityFiber(reader.native,base.ref,observations)
    trials = 0
    while True:
        trials += 1
        spin = base.logical_draw(rng)
        if all((spin & row).bit_count()%2 == rhs for _,row,rhs in fiber.logical):
            return fiber.lift(spin,rng), trials
