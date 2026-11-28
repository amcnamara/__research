"""Exact full sampling after merging disjoint hard crossing tables on the unsigned XOR path."""

from fractions import Fraction as F
from itertools import product

from affine_physical_xor_path import sites, weighted_stage_selector
from deterministic_matching_tilt_scores import components
from joint_positive_path_heat_bath import PositiveRounds
from physical_xor_parent_law import decode_gate_body
from warm_tables_across_hard_parity_blocks import HardRoundPath


def merged_patterns(blocks, patterns, enforced):
    """Enumerate the joint hard supports while retaining the declared order inside each table."""
    owners = {i: h for h, scope in enumerate(blocks) for i in scope}
    ports = [set() for _ in blocks]
    touching = [[] for _ in blocks]
    for mask, allowed in enforced:
        block_ids = {owners[i] for i in sites(mask)}
        root = min(block_ids)
        touching[root].append((mask, allowed))
        for h in block_ids-{root}:
            ports[root].add(h)
            ports[h].add(root)
    groups = sorted((tuple(sorted(group)) for group in components(range(len(blocks)), ports)))
    scopes, choices = [], []
    for group in groups:
        scope = tuple(sorted(i for h in group for i in blocks[h]))
        if len(scope) > 6:
            raise ValueError("a connected hard component exceeds six parities")
        conditions = [table for h in group for table in touching[h]]
        options = []
        for selection in product(*(patterns[h] for h in group)):
            word = sum(bit << i for h, pattern in zip(group, selection) for i, bit in zip(blocks[h], pattern))
            if all((word & mask) in allowed for mask, allowed in conditions):
                options.append(tuple((word >> i) & 1 for i in scope))
        scopes.append(scope)
        choices.append(tuple(sorted(options)))
    return tuple(scopes), tuple(choices)


class PairedHardPath(HardRoundPath):
    """First-round hard triples, a disjoint mixed second round, and hard components of width <=6."""

    mixing_multiplier = 20

    def __init__(self, body, hard, enforced, crossing, eta, copies=24):
        if not F(4, 5) <= F(eta) <= 1:
            raise ValueError("the soft crossing weight must lie in [4/5, 1]")
        super().__init__(body, hard, crossing, eta, copies)
        index = {edge: i for i, edge in enumerate(self.edges)}
        tables = [(tuple(index[tuple(sorted(e))] for e in scope), options) for scope, options in enforced]
        hard_crossing = PositiveRounds(len(self.edges), (tables, ()), eta)
        warm_mask = sum(mask for mask, _ in self.rounds.tables)
        if any(mask & warm_mask for mask, _ in hard_crossing.tables):
            raise ValueError("hard and soft tables of the second round must have disjoint scopes")
        self.blocks, self.patterns = merged_patterns(self.blocks, self.patterns, hard_crossing.tables)

    def weighted_candidates(self, exterior, free, allowed):
        mask = sum(1 << i for i in free)
        fixed = exterior & ~mask
        factors = self.rounds.restricted_weights(fixed, free)
        for pattern in allowed:
            word = fixed | sum(bit << i for i, bit in zip(free, pattern))
            yield word, self.individual(word), factors[pattern]

    def prepare_block(self, exterior, free, allowed):
        if len(free) <= 3:
            return super().prepare_block(exterior, free, allowed)
        candidates = tuple(self.weighted_candidates(exterior, free, allowed))
        by_stage = {stage: word for word, stage, _ in candidates}
        select = weighted_stage_selector((stage, weight) for _, stage, weight in candidates)
        return lambda rng: by_stage[select(rng)]


def from_paired_hard_clauses(clauses, spacer, demand_after, hard, enforced, crossing, eta,
                             parent_pins=None, demand_step=None):
    """Read each table on the named edges of a decoded printed path."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    ids = {v: i for i, v in enumerate(body.parent_ids)}
    layers = [[(tuple(tuple(ids[v] for v in edge) for edge in scope), options) for scope, options in table]
              for table in (hard, enforced, crossing)]
    return PairedHardPath(body, *layers, eta)
