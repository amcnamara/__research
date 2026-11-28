"""Cold signed XOR sampling after exactly summing all spins in spaced first-color stars."""

from collections import Counter
from fractions import Fraction as F
from math import prod

from affine_product_side_search import solve_rows
from passive_packet_perfect_sample import coin
from sampling_cold_native_xor_phases import PhaseGas, printed_packets, set_mask


def sites_of(mask):
    while mask:
        unit = mask & -mask
        yield unit.bit_length() - 1
        mask ^= unit


def color_flips(n, equations):
    _, directions = solve_rows(((mask, 0) for mask, _ in equations), n)
    basis = [d for d in directions if d]
    if len(basis) != 2:
        raise ValueError("expected the four homogeneous class flips")
    a, b = basis
    if any(3 * g.bit_count() != 2*n for g in (a, b, a ^ b)):
        raise ValueError("expected three equal classes")
    return (0, a, b, a ^ b)


def spaced_pivots(n, equations, gauges, load):
    """Choose sites of the color of the first printed variable, using only the scopes."""
    if load not in (1, 2):
        raise ValueError("expected outside incidence budget one or two")
    peers = {v for v in range(n) if all(((g >> v) & 1) == (g & 1) for g in gauges)}
    local = {v: Counter() for v in peers}
    for mask, _ in equations:
        sites = tuple(sites_of(mask))
        pivot, = peers.intersection(sites)
        local[pivot].update(v for v in sites if v != pivot)
    used, selected = Counter(), []
    for v in sorted(peers):
        if all(used[w]+amount <= load for w, amount in local[v].items()):
            selected.append(v)
            used.update(local[v])
    return tuple(selected)


class StarPhases(PhaseGas):
    """Marginal gas on outside coordinates, with an exact full native draw at its entry point."""

    envelope = F(1, 1 << 64)

    @classmethod
    def from_clauses(cls, clauses, *, load=1):
        system = printed_packets(clauses)
        return cls(len(system.variables), system.equations, load)

    def __init__(self, n, equations, load=1):
        self.equations = tuple(equations)
        gauges = color_flips(n, self.equations)
        self.pivots = spaced_pivots(n, self.equations, gauges, load)
        self.load = load
        pivot_bits = set_mask(self.pivots)
        self.outside = tuple(v for v in range(n) if not (1 << v) & pivot_bits)
        index = {v: j for j, v in enumerate(self.outside)}

        def compress(mask):
            return set_mask(index[v] for v in sites_of(mask & ~pivot_bits))

        self.groups = {v: [] for v in self.pivots}
        self.off = []
        for mask, value in self.equations:
            row = (compress(mask), value)
            selected = mask & pivot_bits
            if selected:
                self.groups[selected.bit_length()-1].append(row)
            else:
                self.off.append(row)
        self.gauges = tuple(compress(g) for g in gauges)
        solution = solve_rows(self.off, len(self.outside))
        if solution is None:
            raise ValueError("inconsistent rows outside the public stars")
        origin, directions = solution
        if sum(bool(d) for d in directions) != 2:
            raise ValueError("unexpected extra solutions off the public stars")
        self.centers = tuple(sorted(origin ^ g for g in self.gauges))
        neighborhoods = [set() for _ in self.outside]

        def add_clique(mask):
            members = tuple(sites_of(mask))
            for site in members:
                neighborhoods[site].update(members)

        for mask, _ in self.off:
            add_clique(mask)
        for group in self.groups.values():
            scope = 0
            for mask, _ in group:
                scope |= mask
            add_clique(scope)
        self.ports = tuple(tuple(sorted(ns - {v})) for v, ns in enumerate(neighborhoods))
        if max(map(len, self.ports)) > 142:
            raise ValueError("the contracted graph exceeds the declared degree bound")

    @staticmethod
    def loss(word, equations):
        return sum(((word & mask).bit_count() % 2) ^ value for mask, value in equations)

    def native_loss(self, word):
        return self.loss(word, self.equations)

    def pivot_costs(self, outside):
        for v, group in self.groups.items():
            zero = self.loss(outside, group)
            yield v, zero, len(group)-zero

    def minimum(self):
        costs = tuple(self.pivot_costs(self.centers[0]))
        return sum(min(a, b) for _, a, b in costs), 4 << sum(a == b for _, a, b in costs)

    def word_weight(self, eta, outside):
        eta = F(eta)
        return eta ** self.loss(outside, self.off) * prod(
            eta**a + eta**b for _, a, b in self.pivot_costs(outside))

    def baseline_weight(self, eta):
        return self.word_weight(eta, self.centers[0])

    def activity(self, eta, cutoff=None):
        eta = F(eta)
        if eta <= 0 or eta**(14-6*self.load) > F(1, 1 << 192):
            raise ValueError("expected a positive temperature weight in the contracted activity range")
        base = self.baseline_weight(eta)

        def weight(component):
            if cutoff is not None and len(component) > cutoff:
                return F(0)
            mask = set_mask(component)
            if any((mask ^ g).bit_count() < len(component) for g in self.gauges):
                return F(0)
            ratio = self.word_weight(eta, self.centers[0] ^ mask) / base
            if ratio > self.envelope ** len(component):
                raise ValueError("the native input violates the contracted activity bound")
            return ratio

        return weight

    def pivot_probabilities(self, eta, outside):
        """Rational conditional probabilities for the final draws or coherent rotations."""
        for v, a, b in self.pivot_costs(outside):
            zero, one = F(eta)**a, F(eta)**b
            yield v, one/(zero+one)

    def draw(self, eta, rng):
        outside = super().draw(eta, rng)
        word = set_mask(self.outside[j] for j in sites_of(outside))
        for v, prob in self.pivot_probabilities(eta, outside):
            if coin(prob, rng):
                word |= 1 << v
        return word
