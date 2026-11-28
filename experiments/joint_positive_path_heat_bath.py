"""Perfect full physical sampling for two overlapping positive rounds on the unsigned XOR path."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from random import SystemRandom

from disjoint_xor_parity_blocks import DisjointParityStage
from fractional_matching_orientations import ceiling_log2_ratio, draw_residual
from known_parent_xor_gas import BITS
from physical_xor_parent_law import decode_gate_body
from xor_output_parity_path import ParityPath, ParityStage


class PositiveRounds:
    """Two lists of disjoint local tables in their supplied coordinate order."""

    def __init__(self, width, rounds, eta):
        self.width = width
        self.eta = F(eta)
        if width < 1 or len(rounds) != 2 or not F(1, 1 << 44) <= self.eta <= 1:
            raise ValueError("expected two positive rounds with failure weight in [2^-44, 1]")
        self.tables = []
        self.incident = [[] for _ in range(width)]
        for layer in rounds:
            used = set()
            for sites, accepted in layer:
                sites = tuple(sites)
                if (not 1 <= len(sites) <= 3 or len(set(sites)) != len(sites)
                        or any(i not in range(width) or i in used for i in sites)):
                    raise ValueError("each layer needs disjoint scopes of one to three path edges")
                used.update(sites)
                allowed = set()
                for entry in accepted:
                    if len(entry) != len(sites) or any(bit not in BITS for bit in entry):
                        raise ValueError("invalid preferred table entry")
                    allowed.add(sum(bit << i for i, bit in zip(sites, entry)))
                for i in sites:
                    self.incident[i].append(len(self.tables))
                self.tables.append((sum(1 << i for i in sites), allowed))

    def failures(self, word):
        return sum((word & mask) not in allowed for mask, allowed in self.tables)

    def restricted_weights(self, exterior, free):
        """Discard the common exterior factor and retain every table meeting the free block."""
        tables = [self.tables[j] for j in sorted({j for i in free for j in self.incident[i]})]
        exterior &= ~sum(1 << i for i in free)
        weights = {}
        for pattern in product(BITS, repeat=len(free)):
            word = exterior | sum(bit << i for i, bit in zip(free, pattern))
            failures = sum((word & mask) not in allowed for mask, allowed in tables)
            weights[pattern] = self.eta**failures
        return weights


class WeightedParityBlock(DisjointParityStage):
    """One weighted block, with all remaining individual parities fixed."""

    def __init__(self, source, edges, exterior, free, weights, copies):
        self.weights = weights
        conditions = [(tuple(edges[i] for i in free), weights.keys())]
        fixed = set(range(len(edges))) - set(free)
        conditions += [((edges[i],), (((exterior >> i) & 1,),)) for i in sorted(fixed)]
        super().__init__(source, conditions, copies)

    def _pattern_weights(self, i, pairs):
        weights = super()._pattern_weights(i, pairs)
        if i == 0:
            return [w*self.weights[z] for w, z in zip(weights, self.patterns[0])]
        return weights

    def observation_factor(self, words):
        if not self.allowed(words):
            return 0
        z = tuple(sum(words[g][0] for g in gs) % 2 for gs in self.blocks[0])
        return self.weights[z]


def mixing_steps(free_count, bit_precision, endpoint_precision):
    """Horizon for column influence at most 3/4 and atom floor 2^(-f*bit_precision)."""
    return 4*free_count*(free_count*bit_precision+endpoint_precision+(free_count-1).bit_length()+2)


def perfect_parity_word(width, pins, bit_precision, boolean_sites, prepare_block, exact_mass, rng):
    """Draw on a pinned cube using clamped block draws and a rare exact mass enumeration."""
    pins = {} if pins is None else dict(pins)
    if any(i not in range(width) or bit not in BITS for i, bit in pins.items()):
        raise ValueError("invalid path parity pin")
    free = tuple(i for i in range(width) if i not in pins)
    fixed = sum(bit << i for i, bit in pins.items())
    if not free:
        return fixed
    if len(free) <= 3:
        return prepare_block(fixed, free)(rng)

    def lift(compact):
        return fixed | sum(((compact >> j) & 1) << i for j, i in enumerate(free))

    rare_bits = boolean_sites+2*len(free)+10
    steps = mixing_steps(len(free), bit_precision, rare_bits)
    if rng.getrandbits(rare_bits) == 0:
        masses = [exact_mass(lift(z)) for z in range(1 << len(free))]
        return lift(draw_residual(masses, steps, rare_bits, rng, weight_conversion=None))
    word = lift(rng.getrandbits(len(free)))
    for _ in range(steps):
        site = free[rng.randrange(len(free))]
        word = prepare_block(word & ~(1 << site), (site,))(rng)
    return word


class JointPositivePath:
    """Path edges are internally indexed by their sorted pairs of decoded parent indices."""

    def __init__(self, body, rounds, eta, copies=24):
        self.body, self.copies = body, copies
        base = ParityStage(body.stage, {}, copies)
        self.edges = tuple(tuple(base.scopes[i]) for i in range(len(base.edge_groups)))
        if not self.edges or any(sum(base.base.groups[g].table[0] for g in gs) % 2 for gs in base.edge_groups):
            raise ValueError("the joint sampler requires unsigned aggregate path parities")
        index = {edge: i for i, edge in enumerate(self.edges)}
        indexed = [[(tuple(index[tuple(sorted(e))] for e in edges), choices)
                    for edges, choices in layer] for layer in rounds]
        self.rounds = PositiveRounds(len(self.edges), indexed, eta)
        lam = base.base.penalty
        passive_error = lam/(1+lam)
        odd = (1-(1-2*passive_error)**copies)/2
        self.bit_precision = ceiling_log2_ratio(4*(1-odd)/(odd*self.rounds.eta**2))
        self.boolean_sites = len(body.parent_ids)+len(body.selector_ids)+sum(map(len, body.work_ids))
        self._block_draw = lru_cache(maxsize=2*len(self.edges))(self.prepare_block)

    def individual(self, word):
        fixed = {edge: (word >> i) & 1 for i, edge in enumerate(self.edges)}
        return ParityStage(self.body.stage, fixed, self.copies)

    def exact_mass(self, word):
        return self.individual(word).exact_count()*self.rounds.eta**self.rounds.failures(word)

    def block_stage(self, exterior, free, allowed=None):
        weights = self.rounds.restricted_weights(exterior, free)
        if allowed is not None:
            weights = {pattern: weights[pattern] for pattern in allowed}
        return WeightedParityBlock(self.body.stage, self.edges, exterior, free, weights, self.copies)

    def prepare_block(self, exterior, free, allowed=None):
        stage = self.block_stage(exterior, free, allowed)
        joint = stage.prepare_joint_sampler()
        fixed = exterior & ~sum(1 << i for i in free)

        def draw(rng):
            _, outputs = joint(rng)
            return fixed | sum((sum(outputs[g] for g in gs) % 2) << i for i, gs in zip(free, stage.blocks[0]))
        return draw

    def draw_parities(self, rng=None, pins=None):
        rng = SystemRandom() if rng is None else rng
        return perfect_parity_word(len(self.edges), pins, self.bit_precision, self.boolean_sites,
                                  self._block_draw, self.exact_mass, rng)

    def prepare_sampler(self, pins=None):
        """Return all named Boolean sites and cyclic colors, also under extra individual parity pins."""
        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            word = self.draw_parities(rng, pins)
            return ParityPath(self.body, self.individual(word)).prepare_sampler()(rng)
        return draw


def from_joint_positive_clauses(clauses, spacer, demand_after, rounds, eta, parent_pins=None, demand_step=None):
    """Each table names ordered pairs of printed parents and its preferred local patterns."""
    body = decode_gate_body(clauses, spacer, demand_after, parent_pins, demand_step)
    ids = {v: i for i, v in enumerate(body.parent_ids)}
    internal = [[(tuple(tuple(ids[v] for v in edge) for edge in edges), choices)
                 for edges, choices in layer] for layer in rounds]
    return JointPositivePath(body, internal, eta)
