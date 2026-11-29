"""Rejection and local edits for a biased witness guide in the seven-window compiler."""

from collections import defaultdict
from fractions import Fraction
from itertools import pairwise

from completing_balanced_physical_witnesses import BalancedMaxima, balanced_full_sampler, balanced_orientation_sampler
from compressing_native_right_extension_messages import reduce_equations
from passive_packet_perfect_sample import coin
from signed_pair_summaries_on_affine_sat import clauses_for
from visible_sharing import kernel_basis


def combination(generators, message):
    word = 0
    while message:
        bit = message & -message
        word ^= generators[bit.bit_length()-1]
        message ^= bit
    return word


class AffineWitnesses:
    """Recover the whole solution space directly from four literal corners per scope."""

    def __init__(self, sites, clauses):
        groups = defaultdict(set)
        for clause in clauses:
            ordered = sorted(clause, key=abs)
            scope = tuple(map(abs, ordered))
            if len(set(scope)) != 3 or len(scope) != 3 or min(scope) < 1 or max(scope) > sites:
                raise ValueError("a proper ternary over the declared variables is required")
            corner = sum(int(lit < 0) << i for i, lit in enumerate(ordered))
            groups[scope].add(corner)
        equations = []
        for scope, corners in groups.items():
            phases = {c.bit_count() % 2 for c in corners}
            if len(corners) != 4 or len(phases) != 1:
                raise ValueError("each scope must have a complete forbidden parity class")
            equations.append((sum(1 << (v-1) for v in scope), 1-phases.pop()))
        self.system = reduce_equations(equations)
        if self.system is None:
            raise ValueError("the affine source is inconsistent")
        self.sites = sites
        self.offset = sum(rhs << (row.bit_length()-1) for row, rhs in self.system)
        self.basis = tuple(kernel_basis([row for row, _ in self.system], sites))
        self.size = 1 << len(self.basis)

    def contains(self, word):
        return (0 <= word < 1 << self.sites and
                all((word & row).bit_count() % 2 == rhs for row, rhs in self.system))

    def uniform(self, rng):
        return self.offset ^ combination(self.basis, rng.getrandbits(len(self.basis)))


class RareWitnessGuide:
    """A specified witness has mass 1/(M*2^j), and every other witness has equal mass."""

    def __init__(self, source, j, star=None):
        self.source = source
        self.star = source.offset if star is None else star
        if source.size < 2 or not source.contains(self.star) or type(j) is not int or j < 0:
            raise ValueError("a nonsingleton source, a valid witness and j >= 0 are required")
        self.rare = Fraction(1, source.size << j)
        self.other = (1-self.rare)/(source.size-1)

    def score(self, word):
        if not self.source.contains(word):
            return Fraction(0)
        return self.rare if word == self.star else self.other

    def draw(self, rng):
        if coin(self.rare, rng):
            return self.star
        index = rng.randrange(1, self.source.size)
        return self.star ^ combination(self.source.basis, index)

    def uniform_by_pair(self, rng):
        """Uniformize the affine law with at most two draws and a possibly nonlocal XOR."""
        word = self.draw(rng)
        deficit = self.other-self.rare
        if deficit and coin(1/(1+deficit), rng):
            return word ^ self.draw(rng) ^ self.star
        return word


class GuideOrientationLaw:
    """Generate the near-unit-moment proposal with a fair branch of probability 2^-m."""

    def __init__(self, maxima, guide):
        self.maxima = maxima
        self.guide = guide

    def prepare_label_sampler(self, selector):
        def draw(rng):
            if rng.getrandbits(self.maxima.m) == 0:
                return bytes(rng.getrandbits(1) for _ in range(self.maxima.width))
            return self.maxima.draw(self.guide.draw(rng), rng)
        return draw


def balanced_guide_proposal(sites, clauses, retained, j, *, tolerance=None):
    maxima = BalancedMaxima(sites, clauses, tolerance)
    guide = RareWitnessGuide(AffineWitnesses(sites, maxima.formula), j)
    return balanced_orientation_sampler(maxima, retained, GuideOrientationLaw(maxima, guide))


class EditedUniformWitnesses:
    """Equalize the rare coset by one legal generator move, then thin the other cosets."""

    def __init__(self, guide, radius, generators):
        if radius < 0:
            raise ValueError("the edit radius must be nonnegative")
        self.guide = guide
        self.generators = tuple(generators)
        self.pivots = {}
        for j, word in enumerate(self.generators):
            if word.bit_count() > radius or not guide.source.contains(guide.star ^ word):
                raise ValueError("every generator must be a permitted witness difference")
            row, index = word, 1 << j
            while row:
                top = row.bit_length()-1
                if top not in self.pivots:
                    self.pivots[top] = row, index
                    break
                other, coeff = self.pivots[top]
                row, index = row ^ other, index ^ coeff
            if not row:
                raise ValueError("the supplied edit generators must be independent")
        self.order = 1 << len(self.generators)
        self.mass = guide.rare+(self.order-1)*guide.other
        self.trials = Fraction(self.order, guide.source.size)/self.mass

    def coordinates(self, difference):
        index = 0
        while difference:
            pivot = self.pivots.get(difference.bit_length()-1)
            if pivot is None:
                return None
            row, coeff = pivot
            difference ^= row
            index ^= coeff
        return index

    def transitions(self, word):
        """Conditional trial outcomes (word or rejection, probability) for one supplied draw."""
        index = self.coordinates(word ^ self.guide.star)
        b = self.guide.other
        if index is None:
            probability = self.mass/(self.order*b)
            return ((word, probability), (None, 1-probability))
        if not index:
            return ((word, Fraction(1)),)
        last = index.bit_length()-1
        descendants = 1 << (len(self.generators)-last-1)
        move = descendants*(b-self.guide.rare)/(self.order*b)
        return ((word ^ self.generators[last], move), (word, 1-move))

    def draw(self, rng):
        while True:
            outcomes = self.transitions(self.guide.draw(rng))
            word = outcomes[0][0] if coin(outcomes[0][1], rng) else outcomes[1][0]
            if word is not None:
                return word


def full_sampler_from_guide(sites, clauses, retained, j, radius, generators, *, tolerance=None):
    clauses = tuple(tuple(row) for row in clauses)
    source = AffineWitnesses(sites, clauses)
    guide = RareWitnessGuide(source, j)
    correction = EditedUniformWitnesses(guide, radius, generators)
    return balanced_full_sampler(sites, clauses, retained, correction.draw, tolerance=tolerance)


def path_generators(cells):
    """Flipping one path vertex also flips its one or two incident named increments."""
    vectors = []
    for i in range(cells+1):
        move = 1 << (2*i)
        if i:
            move |= 1 << (2*i-1)
        if i < cells:
            move |= 1 << (2*i+1)
        vectors.append(move)
    return vectors


def partition_source(primary, rng):
    """Three independent six-site parity partitions with private, uniquely determined helpers."""
    if primary < 6 or primary % 6:
        raise ValueError("the primary site count must be a positive multiple of six")
    scopes = []
    last = primary
    for _ in range(3):
        order = rng.sample(range(1, primary+1), primary)
        for start in range(0, primary, 6):
            a, b, c, d, e, f = order[start:start+6]
            u, v, w = range(last+1, last+4)
            scopes.extend(((a, b, u), (u, c, v), (v, d, w), (w, e, f)))
            last += 3
    for a, b in pairwise(range(1, primary+1)):
        last += 1
        scopes.append((a, b, last))
    return last, clauses_for(scopes, 0)
