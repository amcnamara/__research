"""Exact native loss counts and conditional draws from the signed Walsh support."""

from collections import Counter
from fractions import Fraction
from math import prod

from affine_orbit_tests_for_native_pair_merges import coordinate_solver, insert
from affine_selector_fourier_groups import affine_space
from passive_packet_perfect_sample import weighted_index
from residual_loss_after_xor_extraction import walsh_eighths


def active_bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def split_characters(spectrum):
    """Group the nonconstant characters by their binary matroid components."""
    pivots = {}
    basis = [a for a in sorted(spectrum) if a and insert(pivots, a)]
    represent = coordinate_solver(basis)
    parts = {represent(a): w for a, w in spectrum.items() if a}
    neighbors = [set() for _ in basis]
    for mask in parts:
        first, *rest = active_bits(mask)
        for other in rest:
            neighbors[first].add(other)
            neighbors[other].add(first)
    remaining = set(range(len(basis)))
    while remaining:
        stack = [min(remaining)]
        remaining.remove(stack[0])
        sites = []
        while stack:
            v = stack.pop()
            sites.append(v)
            new = neighbors[v] & remaining
            stack.extend(new)
            remaining.difference_update(new)
        sites.sort()
        support = sum(1 << j for j in sites)
        terms = {sum(((mask >> j) & 1) << i for i, j in enumerate(sites)): weight
                 for mask, weight in parts.items() if mask & support}
        yield [basis[i] for i in sites], terms


class NativeLossCounts:
    def __init__(self, system, rank_limit=None):
        coordinates = system.coordinates()
        if coordinates is None:
            raise ValueError("the supplied affine system is inconsistent")
        self.dimension, self.forms = coordinates
        spectrum = walsh_eighths(system.residual, self.forms)
        baseline = spectrum.get(0, 0)
        self.blocks = []
        for basis, terms in split_characters(spectrum):
            if rank_limit is not None and len(basis) > rank_limit:
                raise ValueError("native loss component exceeds the supplied rank limit")
            values = [sum(weight * (1 - 2 * ((a & s).bit_count() % 2))
                          for a, weight in terms.items()) for s in range(1 << len(basis))]
            minimum = min(values)
            assert all((v-minimum) % 8 == 0 for v in values)
            self.blocks.append((basis, [(v-minimum)//8 for v in values]))
            baseline += minimum
        assert baseline % 8 == 0
        self.minimum = baseline // 8
        self.nullity = self.dimension - sum(len(basis) for basis, _ in self.blocks)
        self.suffix = [None] * len(self.blocks) + [{0: 1}]
        for i in reversed(range(len(self.blocks))):
            counts = Counter()
            for cost, multiplicity in Counter(self.blocks[i][1]).items():
                for tail, count in self.suffix[i+1].items():
                    counts[cost+tail] += multiplicity * count
            self.suffix[i] = counts

    def histogram(self):
        return {self.minimum + j: c << self.nullity for j, c in self.suffix[0].items()}

    def complete(self, choices, rng):
        equations = [(a, (s >> j) & 1) for (basis, _), s in zip(self.blocks, choices)
                     for j, a in enumerate(basis)]
        dim, forms = affine_space(self.dimension, equations)
        assert dim == self.nullity
        seed = rng.getrandbits(dim)
        def evaluate(f, u):
            return (f & 1) ^ (((f >> 1) & u).bit_count() % 2)
        u = sum(evaluate(f, seed) << j for j, f in enumerate(forms))
        return {v: evaluate(f, u) for v, f in self.forms.items()}

    def draw_below(self, strict_cutoff, rng):
        possible = [j for j in self.suffix[0] if self.minimum + j < strict_cutoff]
        if not possible:
            raise ValueError("no word passes the supplied strict threshold")
        target = possible[weighted_index([self.suffix[0][j] for j in possible], rng)]
        choices = []
        for i, (_, costs) in enumerate(self.blocks):
            choice = weighted_index([self.suffix[i+1].get(target-c, 0) for c in costs], rng)
            choices.append(choice)
            target -= costs[choice]
        assert target == 0
        return self.complete(choices, rng)

    def thermal_mass(self, odds):
        odds = Fraction(odds)
        if odds <= 0:
            raise ValueError("expected positive native loss odds")
        return (1 << self.nullity) * odds**self.minimum * prod(
            sum(odds**c for c in costs) for _, costs in self.blocks)

    def draw_thermal(self, odds, rng):
        odds = Fraction(odds)
        if odds <= 0:
            raise ValueError("expected positive native loss odds")
        p, q = odds.as_integer_ratio()
        choices = []
        for _, costs in self.blocks:
            top = max(costs)
            choices.append(weighted_index([p**c * q**(top-c) for c in costs], rng))
        return self.complete(choices, rng)
