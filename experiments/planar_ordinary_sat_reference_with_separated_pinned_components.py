"""Exact planar spin sampling with prescribed absolute names in a buffered SAT fiber."""

from collections import defaultdict
from fractions import Fraction

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from planar_cold_responses_on_hidden_sixty_site_stars import PlanePairLaw, pair
from random_column_bases_on_affine_sat import columns_of
from synthesizing_pauli_clause_updates import parity


class AbsolutePlaneSpins:
    """Project absolute spin values using even moments on the original plane graph."""

    def __init__(self, law, fixed):
        self.law = law
        self.fixed = dict(fixed)
        if not self.fixed.keys() <= law.graph.nodes or any(b not in (0,1) for b in self.fixed.values()):
            raise ValueError("absolute evidence needs a named vertex and a bit")
        self.inside = {pair(a,b):self.fixed[a]^self.fixed[b] for a,b in law.graph.edges
                       if a in self.fixed and b in self.fixed}
        self.components = [tuple(sorted(vs)) for vs in nx.connected_components(law.graph)]
        self.initial_components = sum(nx.number_connected_components(law.graph.subgraph(set(vs)&self.fixed.keys()))
                                      for vs in self.components)

    def mass(self, extra=None):
        """Integer spin mass with absolute evidence and optional additional physical edge parities."""
        pins = self.inside.copy()
        for (u,v),bit in (extra or {}).items():
            e = pair(u,v)
            if e not in self.law.factors or bit not in (0,1):
                raise ValueError("relative evidence needs a received edge and a bit")
            if e in pins and pins[e] != bit:
                return 0
            pins[e] = bit
        constraints = nx.Graph()
        constraints.add_nodes_from(self.law.graph)
        constraints.add_edges_from((a,b,{"value":h}) for (a,b),h in pins.items())
        roots = {}
        for group in nx.connected_components(constraints):
            root = min(group)
            delta = {root:0}
            for a,b in nx.bfs_edges(constraints,root):
                delta[b] = delta[a]^constraints[a][b]["value"]
            if any(delta[a]^delta[b] != info["value"] for a,b,info in constraints.subgraph(group).edges(data=True)):
                return 0
            targets = {delta[v]^self.fixed[v] for v in group if v in self.fixed}
            if len(targets)>1:
                return 0
            if targets:
                roots[root] = targets.pop()
        total = self.law.mass(pins)
        if not total:
            return 0
        result = Fraction(total)
        for group in self.components:
            anchors = [v for v in group if v in roots]
            if not anchors:
                continue
            first = anchors[0]
            numerator = total
            for subset in range(1,1<<(len(anchors)-1)):
                terminals = set()
                flip = 0
                for i in indices(subset):
                    vertex = anchors[i+1]
                    terminals.symmetric_difference_update((first,vertex))
                    flip ^= roots[first]^roots[vertex]
                moment = self.law.character_mass(terminals,pins)
                numerator += -moment if flip else moment
            # Edge evidence preserves independence of the underlying graph components.
            result *= Fraction(numerator,total << len(anchors))
        if result<0 or result.denominator != 1:
            raise ArithmeticError("absolute spin evidence did not give a nonnegative integer mass")
        return result.numerator

    def draw(self, rng):
        pins = self.inside.copy()
        total = self.mass()
        if not total:
            raise ValueError("the prescribed absolute spins have zero weight")
        values = {}
        for group in self.components:
            anchors = [v for v in group if v in self.fixed]
            root = anchors[0] if anchors else group[0]
            values[root] = self.fixed[root] if anchors else rng.randrange(2)
            for a,b in nx.bfs_edges(self.law.graph,root):
                e = pair(a,b)
                if b in self.fixed:
                    bit = values[a]^self.fixed[b]
                elif e in pins:
                    bit = pins[e]
                else:
                    one = self.mass(pins | {e:1})
                    if not 0<=one<=total:
                        raise ArithmeticError("relative masses do not partition the absolute evidence")
                    bit = int(rng.randrange(total)<one)
                    total = one if bit else total-one
                pins[e] = bit
                values[b] = values[a]^bit
        return values


class BufferedBundleWords:
    """The incidence groups and uniform named lift shared by buffered spin references."""

    def __init__(self, fibers, frame, weight):
        if frame<0 or frame.bit_length()>fibers.sites:
            raise ValueError("frame is outside the named input")
        self.sites = fibers.sites
        self.pinned = fibers.pinned
        self.fixed_word = frame & self.pinned
        self.weight = Fraction(weight)
        if not 0 < self.weight <= 1:
            raise ValueError("the ordinary row weight must be positive and at most one")
        self.scalar = 1
        masks = defaultdict(int)
        for site,column in enumerate(columns_of(fibers.records,self.sites)):
            if column:
                masks[column] |= 1 << site
        scopes = [[] for _ in fibers.records]
        self.bundles = tuple(masks[col] for col in sorted(masks))
        for vertex,column in enumerate(sorted(masks)):
            for i in indices(column):
                scopes[i].append(vertex)
        self.absolute = {i:parity(block & self.fixed_word) for i,block in enumerate(self.bundles)
                         if not (block & ~self.pinned)}
        self.pivots = {i:(block & ~self.pinned) & -(block & ~self.pinned)
                       for i,block in enumerate(self.bundles) if block & ~self.pinned}
        self.signed_scopes = tuple((tuple(scope),h) for scope,(_,h) in zip(scopes,fibers.records,strict=True))
        self.rows = len(self.signed_scopes)

    @property
    def partition(self):
        lifts = self.sites-self.pinned.bit_count()-len(self.pivots)
        return Fraction((1<<lifts)*self.scalar*self.spins.mass(),self.weight.denominator**self.rows)

    def draw(self, rng):
        return self.lift(self.spins.draw(rng),rng)

    def lift(self, spins, rng):
        """Fill every free named bit uniformly at the supplied bundle parities."""
        word = (rng.getrandbits(self.sites) & ~self.pinned) | self.fixed_word
        for i,bit in self.pivots.items():
            if parity(self.bundles[i] & word) != spins[i]:
                word ^= bit
        return word


class PlanarBufferedReference(BufferedBundleWords):
    """Use separated absolute spin moments on the original received planar graph."""

    def __init__(self, fibers, frame, weight):
        super().__init__(fibers,frame,weight)
        fixed = self.absolute.copy()
        factors = []
        for scope,h in self.signed_scopes:
            if len(scope)==1:
                fixed[-1] = 0
                edge = (-1,scope[0])
            elif len(scope)==2:
                edge = scope
            else:
                raise ValueError("a planar pair chart needs one or two incidence classes per row")
            factors.append((edge,h))
        self.spins = AbsolutePlaneSpins(PlanePairLaw([e for e,_ in factors],factors,self.weight),fixed)


def planar_reference(fibers, frame, weight, rng):
    """First-fiber callback for the unmodified reversible amplifier."""
    return PlanarBufferedReference(fibers,frame,weight).draw(rng)
