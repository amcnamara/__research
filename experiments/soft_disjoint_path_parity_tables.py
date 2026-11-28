"""Full physical draws and scores for one disjoint round with a positive failure weight."""

from fractions import Fraction
from itertools import product

from disjoint_xor_parity_blocks import DisjointParityStage
from known_parent_xor_gas import BITS
from physical_xor_parent_law import decode_gate_body
from xor_output_parity_path import ParityPath


class SoftDisjointParityStage(DisjointParityStage):
    def __init__(self, source, conditions, mismatch_weight, copies=24):
        self.mismatch_weight = Fraction(mismatch_weight)
        if not 0 < self.mismatch_weight <= 1:
            raise ValueError("the mismatch weight must be in (0, 1]")
        requested = [(tuple(edges), frozenset(tuple(z) for z in choices)) for edges, choices in conditions]
        # The hard-table constructor validates scopes and entries. An empty preferred
        # table gives every pattern the same soft factor.
        nonempty = [(edges, choices or [(0,)*len(edges)]) for edges, choices in requested]
        super().__init__(source, nonempty, copies)
        self.preferred = tuple(choices for _, choices in requested)+tuple(
            frozenset(options) for options in self.patterns[len(requested):])
        self.patterns = tuple(tuple(product(BITS, repeat=len(block))) for block in self.blocks)

    def _pattern_weights(self, i, pairs):
        weights = super()._pattern_weights(i, pairs)
        preferred = self.preferred[i]
        return [w if z in preferred else self.mismatch_weight*w for w, z in zip(weights, self.patterns[i])]

    def observation_factor(self, words):
        failures = 0
        for block, preferred in zip(self.blocks, self.preferred):
            pattern = tuple(sum(words[g][0] for g in edge) % 2 for edge in block)
            failures += pattern not in preferred
        return self.mismatch_weight**failures


def from_soft_block_clauses(clauses, spacer, demand_after, conditions, mismatch_weight,
                            parent_pins=None, demand_step=None):
    """Each condition lists ordered printed parent pairs and the preferred parity tuples."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    index = {v: i for i, v in enumerate(body.parent_ids)}
    internal = [(tuple(tuple(sorted(index[v] for v in edge)) for edge in edges), choices)
                for edges, choices in conditions]
    return ParityPath(body, SoftDisjointParityStage(body.stage, internal, mismatch_weight))
