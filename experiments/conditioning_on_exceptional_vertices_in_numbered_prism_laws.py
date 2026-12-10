"""Condition on a discovered deletion set, approximate its residual partition weights, and lift a named draw."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import prod

import networkx as nx

from few_field_draws_from_numbered_ornamented_sat_stars import NumberedFewFieldSAT
from reading_independent_set_laws_from_numbered_prism_measurements import MeasuredIndependentSetReference, UnitHardCore


def find_exceptions(graph, activity, limit, stats):
    """Iteratively deepen a seven-way hitting-set search after charging all nonunit vertices."""
    forced = frozenset(v for v in graph if activity[v] != 1)
    if len(forced) > limit:
        raise ValueError("too many nonunit vertices for the exception budget")

    def search(removed, left):
        stats["branch nodes"] += 1
        witness = None
        high_degree = 0
        for v in graph:
            if v not in removed:
                neighbors = graph[v].keys() - removed
                if len(neighbors) >= 6:
                    high_degree += 1
                    rank = (len(neighbors), -v)
                    if witness is None or rank > witness[0]:
                        witness = (rank, [v, *sorted(neighbors)[:6]])
        if witness is None:
            return removed
        # Every high-degree vertex must lie in a remaining deletion's closed neighborhood.
        if high_degree > left * (1 + witness[0][0]):
            return None
        for candidate in witness[1]:
            result = search(removed | {candidate}, left - 1)
            if result is not None:
                return result
        return None

    for extra in range(limit-len(forced)+1):
        found = search(forced,extra)
        if found is not None:
            return tuple(sorted(found))
    raise ValueError("no deletion set fits the exception budget")


@dataclass
class Sector:
    chosen: frozenset
    factor: Fraction
    surviving: tuple
    unit: UnitHardCore


class ExceptionalHardCore:
    """A rational mixture over independent choices of the recovered exceptional vertices."""

    def __init__(self, graph, activity, *, limit=None):
        if limit is None:
            limit = (len(graph)+1).bit_length()-1
        if type(limit) is not int or limit < 0:
            raise ValueError("the exception budget must be a nonnegative integer")
        self.stats = Counter()
        self.exceptions = find_exceptions(graph,activity,limit,self.stats)
        bad = set(self.exceptions)
        self.sectors = []
        residual = {}
        for bits in range(1<<len(self.exceptions)):
            chosen = frozenset(v for j,v in enumerate(self.exceptions) if bits & (1<<j))
            if any(u in chosen for v in chosen for u in graph[v]):
                continue
            blocked = bad.union(*(graph[v].keys() for v in chosen))
            surviving = tuple(v for v in graph if v not in blocked)
            if surviving not in residual:
                local = nx.relabel_nodes(graph.subgraph(surviving),{v:i for i,v in enumerate(surviving)},copy=True)
                residual[surviving] = UnitHardCore(local,tuple(activity[v] for v in surviving))
            self.sectors.append(Sector(chosen,prod((activity[v] for v in chosen),start=Fraction(1)),
                                       surviving,residual[surviving]))
        self.stats["priced sectors"] = len(self.sectors)
        self.stats["residual graphs"] = len(residual)
        self._tolerance, self._weights = None, ()

    def weights(self, tolerance):
        tolerance = Fraction(tolerance)
        if tolerance != self._tolerance:
            values = {}
            for sector in self.sectors:
                if sector.unit not in values:
                    values[sector.unit] = sector.unit.partition(tolerance)
            self._weights = tuple(s.factor*values[s.unit] for s in self.sectors)
            self._tolerance = tolerance
        return self._weights

    def partition(self, tolerance):
        return sum(self.weights(tolerance))

    def draw(self, rng, tolerance):
        weights = self.weights(tolerance)
        remaining = sum(weights)
        for sector, weight in zip(self.sectors,weights,strict=True):
            p = weight/remaining
            if rng.randrange(p.denominator) < p.numerator:
                selected = sector.unit.draw(rng,tolerance)
                return sector.chosen | frozenset(sector.surviving[i] for i in selected)
            remaining -= weight
        raise ArithmeticError("the normalized sector weights did not select a sector")


def exception_reference(reader, pins, observations, *, limit=None, weight=None):
    def prepare(graph,activity):
        return ExceptionalHardCore(graph,activity,limit=limit)
    return MeasuredIndependentSetReference(reader,pins,observations,weight=weight,sampler_factory=prepare)


def draw_numbered_with_exceptions(printed, pins, observations, rng, epsilon=Fraction(1,64), *, limit=None, weight=None):
    reader = NumberedFewFieldSAT(printed)
    model = exception_reference(reader,pins,observations,limit=limit,weight=weight)
    return reader.native.complete(model.draw(rng,epsilon))
