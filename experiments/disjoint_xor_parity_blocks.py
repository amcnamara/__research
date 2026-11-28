"""Condition on disjoint four-edge tables, or on path intervals of up to twelve edges."""

from fractions import Fraction as F
from math import prod

from known_parent_xor_gas import BITS
from passive_packet_perfect_sample import weighted_index
from physical_xor_parent_law import decode_gate_body
from xor_output_parity_path import ParityPath, ParityStage, output_pairs, parity_suffix, sample_work_words


class DisjointParityStage(ParityStage):
    def __init__(self, source, conditions, copies=24):
        super().__init__(source, {}, copies)
        edge_copies = {self.scopes[i]: gs for i, gs in enumerate(self.edge_groups)}
        self.parity_edges = tuple(edge_copies)
        remaining = set(edge_copies)
        blocks, patterns = [], []
        all_intervals = True
        for edges, allowed in conditions:
            edges = tuple(tuple(sorted(e)) for e in edges)
            if not 1 <= len(edges) <= 12 or len(set(edges)) != len(edges) or not set(edges) <= remaining:
                raise ValueError('each condition must use one to twelve previously unused path edges')
            # In the decoded simple path a set of edges has |E|+1 vertices
            # exactly when it is one interval, regardless of its presentation order.
            if len({v for e in edges for v in e}) != len(edges)+1:
                all_intervals = False
            allowed = tuple(sorted({tuple(z) for z in allowed}))
            if not allowed or any(len(z) != len(edges) or any(b not in BITS for b in z) for z in allowed):
                raise ValueError('a condition needs a nonempty table of compatible parity words')
            blocks.append(tuple(edge_copies[e] for e in edges))
            patterns.append(allowed)
            remaining.difference_update(edges)
        if not all_intervals and any(len(block) > 4 for block in blocks):
            raise ValueError('when any table exceeds four edges, every table must be a path interval')
        for e in sorted(remaining):
            blocks.append((edge_copies[e],))
            patterns.append(((0,), (1,)))
        self.blocks = tuple(blocks)
        self.patterns = tuple(patterns)
        self._set_output_blocks(tuple(tuple(g for gs in block for g in gs) for block in self.blocks))

    def _split(self, i, tables):
        cursor = 0
        for ids in self.blocks[i]:
            groups = [self.base.groups[g] for g in ids]
            seq = tables[cursor:cursor+len(ids)]
            yield ids, groups, seq, parity_suffix(output_pairs(groups, seq))[0]
            cursor += len(ids)

    def _pattern_weights(self, i, pairs):
        return [prod(pair[z] for pair, z in zip(pairs, pattern)) for pattern in self.patterns[i]]

    def block_mass(self, i, tables):
        if i >= len(self.blocks):
            return prod(sum(t) for t in tables)
        return sum(self._pattern_weights(i, [pair for _, _, _, pair in self._split(i, tables)]))

    def block_words(self, i, tables, rng):
        if i >= len(self.blocks):
            ids = self.members[i]
            words = sample_work_words([self.base.groups[g] for g in ids], tables, None, rng)
            return dict(zip(ids, words))
        pieces = list(self._split(i, tables))
        weights = self._pattern_weights(i, [piece[3] for piece in pieces])
        pattern = self.patterns[i][weighted_index(weights, rng)]
        words = {}
        for (ids, groups, seq, _), target in zip(pieces, pattern):
            words.update(zip(ids, sample_work_words(groups, seq, target, rng)))
        return words

    def reference_pattern_weights(self, i, b):
        lam = self.base.penalty
        p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
        pairs = []
        for groups in self.blocks[i]:
            offset = b*(sum(self.base.groups[g].table[0] for g in groups) % 2)
            mean = (-1)**offset*(1-2*p)**len(groups)
            pairs.append(((1+mean)/2, (1-mean)/2))
        return self._pattern_weights(i, pairs)

    def reference(self, b):
        return self.source.reference(b)*prod(sum(self.reference_pattern_weights(i, b))
                                             for i in range(len(self.blocks)))

    def allowed(self, words):
        return all(tuple(sum(words[g][0] for g in gs) % 2 for gs in block) in options
                   for block, options in zip(self.blocks, self.patterns))


def host_bound(block_size, coupling=1):
    """Uniform upper bound using a*J*kappa <= 1/700 and a > 96."""
    s, j = block_size, coupling
    if s < 1 or j < 1:
        raise ValueError('block size and coupling must be positive')
    selectors = 960*s*s+244*s
    spacers = 4*s*(2016*s+2)+max(2016*s, 32*j+1008*s+2+F(2, 96))
    return F(selectors, 2**96) + F(spacers, 700*1024*j)


def interval_host_bound(block_size=12, coupling=2):
    """Raw-rate bound for intervals at original strengths, for integer J >= 2."""
    s, j = block_size, coupling
    if not 1 <= s <= 12 or j < 2:
        raise ValueError('expected intervals of length 1 to 12 and coupling at least two')
    # A spacer reads two blocks/pins. Each initial interval meets at most two
    # other intervals through its endpoint parents, hence six joined blocks.
    parents = 2*(s+1)
    selectors = max(240*s, 120*s+8) + 6*120*s + parents
    spacers = max(2016*s, 32*j+1008*s+2+F(2, 96)) + 6*1008*s + 2*parents
    return F(selectors, 2**96) + F(spacers, 700*1024*j)


def from_block_clauses(clauses, spacer, demand_after, conditions, parent_pins=None, demand_step=None):
    """Each entry gives ordered printed parent pairs and the accepted local syndrome tuples."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    index = {v: i for i, v in enumerate(body.parent_ids)}
    internal = [(tuple(tuple(sorted(index[v] for v in edge)) for edge in edges), allowed)
                for edges, allowed in conditions]
    return ParityPath(body, DisjointParityStage(body.stage, internal))


def from_paired_clauses(clauses, spacer, demand_after, pairs, parent_pins=None, demand_step=None):
    """A matching entry is (first printed parent pair, second printed parent pair, required XOR)."""
    conditions = [((first, second), ((0, s), (1, 1 ^ s))) for first, second, s in pairs]
    return from_block_clauses(clauses, spacer, demand_after, conditions, parent_pins, demand_step)
