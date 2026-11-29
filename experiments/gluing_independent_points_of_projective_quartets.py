"""Recognize complete projective blocks and condition them on independent shared point values."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from random import SystemRandom

from conditional_implication_moments import solve_gf2
from equality_sign_queries import rank
from projective_line_native_profiles import ProjectiveLines
from recovering_signed_five_row_paths import recover_printed_junctions
from sampling_signed_projective_line_quartets import COLD, ProjectiveQuartetLaw, complete_minimum_source_word
from winding_at_signed_five_row_junctions import complete_source_word, signed_groups


def print_named_blocks(dimension, specifications):
    """Build each signed block with its specified external sites and disjoint private points."""
    g = ProjectiveLines(dimension)
    specifications = [(dict(ports), signs) for ports,signs in specifications]
    public = {name for ports,_ in specifications for name in ports.values()}
    if any(type(v) is not int or v <= 0 for v in public):
        raise ValueError("expected positive external names")
    cursor = max(public, default=0)
    rows, charts = [], []
    for ports, signs in specifications:
        if len(set(ports.values())) != len(ports) or not ports.keys() <= set(range(1,g.order)):
            raise ValueError("distinct local points must receive distinct external names")
        chart = dict(ports)
        for a in range(1,g.order):
            if a not in chart:
                cursor += 1
                chart[a] = cursor
        rows.extend(tuple(chart[abs(v)] if v > 0 else -chart[abs(v)] for v in row)
                    for row in g.raw_rows(signs))
        charts.append(chart)
    return tuple(rows), tuple(charts)


def split_private_blocks(rows):
    """Assign rows by the private point neighborhoods of equal-width complete blocks."""
    neighborhoods = defaultdict(set)
    for scope in signed_groups(rows):
        for a,b in combinations(scope,2):
            neighborhoods[a].add(b)
            neighborhoods[b].add(a)
    if not neighborhoods:
        raise ValueError("expected a nonempty assembly")
    p = 1 + min(map(len,neighborhoods.values()))
    if p < 7 or p & (p+1):
        raise ValueError("the private neighborhoods do not have a common projective width")
    blocks = sorted({tuple(sorted(neighbors | {a})) for a,neighbors in neighborhoods.items()
                     if len(neighbors) == p-1})
    owners = defaultdict(set)
    for i, block in enumerate(blocks):
        for a in block:
            owners[a].add(i)
    if set(owners) != set(neighborhoods):
        raise ValueError("a printed point has no private-neighborhood block")
    shared = {a for a,uses in owners.items() if len(uses) > 1}
    assigned = [[] for _ in blocks]
    for row in rows:
        a,b,c = map(abs,row)
        uses = owners[a] & owners[b] & owners[c]
        if len(uses) != 1:
            raise ValueError("each clause must have a unique projective block")
        assigned[next(iter(uses))].append(row)
    return blocks,assigned,shared


class IndependentPointAssembly:
    def __init__(self, rows, decorated=False, t=COLD, *, pins=None):
        self.rows = tuple(tuple(row) for row in rows)
        self.output_coordinates = None
        self.decorated, self.t = decorated, Q(t)
        blocks,assigned,self.shared = split_private_blocks(self.rows)
        self.pins = {} if pins is None else dict(pins)
        if not self.pins.keys() <= self.shared or any(bit not in (0,1) for bit in self.pins.values()):
            raise ValueError("pins must fix Boolean values on shared sites")
        self.models, self.ports = [], []
        for block, local_rows in zip(blocks, assigned):
            law = ProjectiveQuartetLaw(local_rows, decorated, self.t)
            if set(law.names[1:]) != set(block):
                raise ValueError("the literal projective points disagree with their private neighborhood")
            ports = tuple((a,v) for a,v in enumerate(law.names) if v in self.shared)
            if rank([a for a,_ in ports]) != len(ports):
                raise ValueError("the shared projective points in a block are dependent")
            self.models.append(law)
            self.ports.append(ports)

    @classmethod
    def from_printed(cls, printed, t=COLD, *, pins=None):
        rows, decorated, coordinates = recover_printed_junctions(printed)
        law = cls(rows,decorated,t,pins=pins)
        law.output_coordinates = coordinates
        return law

    def _output(self, word):
        if self.output_coordinates is None:
            return word
        return {abs(actual):word[v] ^ (actual<0) for v,actual in self.output_coordinates.items()}

    def _sources(self, values, rng):
        result = dict(values)
        for law, ports in zip(self.models,self.ports):
            word = law.minimizing_junction() if rng is None else law.sample_junction(rng)
            shift = solve_gf2((a, values[v] ^ (word >> (a-1) & 1)) for a,v in ports)
            assert shift is not None
            result.update(law.source_bits(word ^ law.geometry.linear[shift]))
        return result

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        values = {a:rng.randrange(2) for a in self.shared - self.pins.keys()} | self.pins
        sources = self._sources(values,rng)
        return self._output(complete_source_word(self.rows,self.decorated,self.t,sources,rng))

    def minimum_word(self):
        values = dict.fromkeys(self.shared,0) | self.pins
        return self._output(complete_minimum_source_word(self.rows,self.decorated,self._sources(values,None)))

    def relative_partition(self, epsilon):
        epsilon = Q(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must belong to (0,1]")
        b = len(self.models)
        exponent = 1+len(self.shared)-len(self.pins)-b-sum(map(len,self.ports))
        return Q(2)**exponent * prod(law.relative_partition(epsilon/(2*b)) for law in self.models)
