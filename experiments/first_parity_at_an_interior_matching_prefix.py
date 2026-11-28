"""Print a proper hard matching prefix and sum every formula table in its unmatched tail."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import lcm
from random import SystemRandom

from affine_path_uniform_filter import guarded
from affine_physical_xor_path import disjoint_stage_sampler
from check_affine_xor_path_evidence import encode, evidence_scopes
from disjoint_xor_parity_blocks import DisjointParityStage
from exact_probe_separators import components


def formula_tables(clauses):
    coordinates = 7*len(clauses)
    for i in range(coordinates):
        yield (6*i, 6*i+2, 6*i+4), ((0, 0, 0), (1, 1, 1))
    used = [0]*coordinates
    for logical, rhs in evidence_scopes(clauses):
        physical = []
        for i in sorted(logical):
            if used[i] == 3:
                raise ValueError("a syndrome is needed by more than three printed checks")
            physical.append(6*i+2*used[i]+1)
            used[i] += 1
        allowed = tuple(x for x in product((0, 1), repeat=len(physical)) if sum(x) % 2 == rhs)
        yield tuple(physical), allowed


def projected_round(tables, pins):
    """Compile a pinned prefix into a single round, including every crossing and tail table."""
    for edge, value in sorted(pins.items()):
        if value not in (0, 1):
            raise ValueError("each pinned parity must be a bit")
        yield (edge,), ((value,),)
    for edges, allowed in tables:
        free = tuple(j for j, edge in enumerate(edges) if edge not in pins)
        patterns = {tuple(x[j] for j in free) for x in allowed
                    if all(edge not in pins or x[j] == pins[edge] for j, edge in enumerate(edges))}
        if not patterns:
            raise ValueError("the supplied prefix violates a formula table")
        if free:
            yield tuple(edges[j] for j in free), tuple(sorted(patterns))


def round_given_prefix(clauses, prefix):
    """The result accepts exactly A, the prefix matching and this supplied physical parity prefix."""
    if len(prefix) % 42 or len(prefix) > 42*len(clauses):
        raise ValueError("the prefix must consist of complete 42-edge clause blocks")
    if any(a != b for a, b in zip(prefix[::2], prefix[1::2])):
        raise ValueError("the supplied prefix violates the consecutive matching")
    return list(projected_round(formula_tables(clauses), dict(enumerate(prefix))))


def prefix_words(clauses, cut):
    """Enumerate distinct compatible physical parity prefixes using their decoded variables."""
    if cut not in range(len(clauses)+1):
        raise ValueError("invalid matched prefix length")
    rows = clauses[:cut]
    names = sorted({abs(x) for row in rows for x in row})
    for values in product((0, 1), repeat=len(names)):
        assignment = dict(zip(names, values))
        word = []
        for row in rows:
            local = encode([row], assignment)
            for j in range(7):
                word.extend([(local >> j) & 1]*6)
        yield tuple(word)


def prepare_prefix_sampler(body, edge_order, clauses, cut, copies=24):
    """Exact full sampler whose setup enumerates the compatible prefixes on the named path."""
    if len(edge_order) != 42*len(clauses):
        raise ValueError("expected 42 printed path edges per guarded triple")
    names = {v: i for i, v in enumerate(body.parent_ids)}
    edges = [tuple(sorted(names[v] for v in pair)) for pair in edge_order]
    actual = {tuple(sorted(body.stage.reads[g])) for g, group in enumerate(body.stage.base.groups)
              if group.kind == "copy"}
    if len(set(edges)) != len(edges) or set(edges) != actual:
        raise ValueError("the supplied order must list every actual parent edge once")

    def stages():
        for word in prefix_words(clauses, cut):
            tables = [(tuple(edges[i] for i in indices), allowed)
                      for indices, allowed in round_given_prefix(clauses, word)]
            yield DisjointParityStage(body.stage, tables, copies)

    sampler = disjoint_stage_sampler(body, stages())
    return lambda rng=None: sampler(SystemRandom() if rng is None else rng)


@dataclass(frozen=True)
class Tail:
    triples: int
    agreements: int
    oppositions: int
    crossing: tuple

    @property
    def unused(self):
        return 9*self.triples-2*(self.agreements+self.oppositions)-len(self.crossing)

    def shared_weight(self, odds):
        return ((1+odds**3)**(7*self.triples)*(3*odds+odds**3)**(4*self.triples)
                *(1+odds**2)**self.agreements*(2*odds)**self.oppositions*(1+odds)**self.unused)

    def forced_ones(self, assignment):
        return sum(assignment[abs(lit)] == (lit < 0) for lit in self.crossing)


def tail_inventory(clauses, cut):
    if cut not in range(len(clauses)+1):
        raise ValueError("invalid number of matched clause blocks")
    before = {abs(lit) for row in clauses[:cut] for lit in row}
    previous = {}
    binary = Counter()
    crossing = []
    for row in clauses[cut:]:
        for lit in row:
            variable = abs(lit)
            if variable in previous:
                binary[(lit < 0) != previous[variable]] += 1
            elif variable in before:
                crossing.append(lit)
            previous[variable] = lit < 0
    return Tail(len(clauses)-cut, binary[False], binary[True], tuple(crossing))


def variable_components(rows):
    neighbors = defaultdict(set)
    for row in rows:
        sites = set(map(abs, row))
        for v in sites:
            neighbors[v].update(sites-{v})
    return components(neighbors, neighbors)


@dataclass(frozen=True)
class InteriorInstance:
    old: tuple
    core: int
    clauses: tuple
    cut: int
    switch: int
    repeats: int


def padded_prefix(rows, fraction=Fraction(3, 4)):
    rows = tuple(tuple(row) for row in rows)
    if not rows or any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in rows):
        raise ValueError("expected signed triples on positive variable names")
    fraction = Fraction(fraction)
    if not Fraction(33, 65) < fraction < 1:
        raise ValueError("the promise-preserving construction uses a fraction strictly between 33/65 and one")
    beta = (65*fraction-1)/64
    unit = lcm(32, beta.denominator)
    copies = unit*((256+unit-1)//unit)
    repeats = int(beta*copies)
    core = rows*repeats
    tail_length = (copies-repeats)*len(rows)
    fresh = max(abs(v) for row in rows for v in row)+1
    representatives = sorted(min(part) for part in variable_components(rows))
    tail = []
    for j in range(tail_length):
        middle = representatives[j] if j < len(representatives) else fresh+tail_length+1+j
        tail.append((fresh+j, middle, fresh+j+1))
    old = core+tuple(tail)
    calibration = len(old)//32
    variables = max(abs(v) for row in old for v in row)
    clauses = tuple(guarded(old, variables, calibration))
    return InteriorInstance(old, len(core), clauses, calibration+2*len(core), variables+1, repeats)
