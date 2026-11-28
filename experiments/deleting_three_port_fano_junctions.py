"""Count and perfectly sample native ternary junctions by deleting correlated neighbors."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import isqrt, prod

from counting_cubic_fano_port_words import CountedPortProposal
from thermal_fano_exterior_sampling import ceil_log2


BITS = (0, 1)


@lru_cache(maxsize=32768)
def log_odds_coefficient(ratio):
    """Outward rational bound on |sqrt(ratio)-1|/(sqrt(ratio)+1)."""
    floor = min(ratio, 1 / ratio)
    scale = 1 << 24
    root = isqrt(floor.numerator * scale ** 2 // floor.denominator)
    return F(scale - root, scale + root)


@dataclass(frozen=True)
class Factor:
    sites: tuple
    values: tuple

    def pin(self, site, bit):
        idx = self.sites.index(site)
        shift = len(self.sites) - idx - 1
        values = tuple(w for i, w in enumerate(self.values) if ((i >> shift) & 1) == bit)
        return Factor(self.sites[:idx] + self.sites[idx+1:], values)

    def ordered(self, sites):
        """Lexicographic values in the supplied order of the sites."""
        shifts = [len(sites)-1-self.sites.index(v) for v in sites]
        return tuple(self.values[sum(b << j for b, j in zip(bits, shifts))]
                     for bits in product(BITS, repeat=len(sites)))


def binary_bound(values):
    a, b, c, d = values
    return log_odds_coefficient(a * d / (b * c))


def ternary_bound(values):
    """Return the three-input Lipschitz bound and a row for the auxiliary unary."""
    odds = [values[4+j] / values[j] for j in range(4)]
    primary = max(log_odds_coefficient(r / s) for r in odds[:2] for s in odds[2:])
    secondary = max(log_odds_coefficient(odds[i] / odds[i+1]) for i in (0, 2))
    within, base = min((binary_bound(values[4*b:4*b+4]), b) for b in BITS)
    return primary * (1 + 2 * within) + secondary, base


@lru_cache(maxsize=4096)
def deletion_rule(factor, root):
    neighbors = tuple(v for v in factor.sites if v != root)
    if len(neighbors) == 1:
        values = factor.ordered((root,) + neighbors)
        return binary_bound(values), neighbors, values, F(1)
    choices = []
    for order in (neighbors, neighbors[::-1]):
        values = factor.ordered((root,) + order)
        bound, base = ternary_bound(values)
        unary = values[4*base+1] / values[4*base]
        choices.append((bound, order, values, unary))
    return min(choices)


def absorb(factor, fields, interactions):
    if len(factor.sites) == 1:
        fields[factor.sites[0]] *= factor.values[1] / factor.values[0]
    elif factor.sites:
        interactions.append(factor)


def pin_problem(site, bit, fields, interactions):
    after = dict(fields)
    del after[site]
    factors = []
    for f in interactions:
        if site in f.sites:
            absorb(f.pin(site, bit), after, factors)
        else:
            factors.append(f)
    return after, factors


def conditional_masses(values, unary, x_odds, y_odds):
    """Both factor expectations on the same correlated child law, up to a common scale."""
    sums = []
    for a in BITS:
        mass = F(0)
        for x, odds in enumerate(y_odds):
            i = 4*a + 2*x
            row = (values[i] + values[i+1] * odds / unary) / (1 + odds)
            mass += row * (x_odds if x else 1)
        sums.append(mass)
    return sums


def exact_small_odds(root, fields, factors):
    sites = tuple(sorted(fields))
    masses = [F(0), F(0)]
    for bits in product(BITS, repeat=len(sites)):
        word = dict(zip(sites, bits))
        value = prod(fields[v] for v in sites if word[v])
        for f in factors:
            index = 0
            for v in f.sites:
                index = 2 * index + word[v]
            value *= f.values[index]
        masses[word[root]] += value
    return masses[1] / masses[0]


def odds_requests(root, fields, factors, depth):
    incident = [f for f in factors if root in f.sites]
    if not incident:
        return fields[root]
    if len(fields) <= 4:
        return exact_small_odds(root, fields, factors)
    if depth == 0:
        return F(1)
    others = [f for f in factors if root not in f.sites]
    result = fields[root]
    for k, current in enumerate(incident):
        rest = dict(fields)
        del rest[root]
        background = list(others)
        for j, f in enumerate(incident):
            if j != k:
                absorb(f.pin(root, int(j < k)), rest, background)
        _, neighbors, values, unary = deletion_rule(current, root)
        x = neighbors[0]
        if len(neighbors) == 1:
            odds = yield x, rest, background, depth-1
            result *= (values[2]+values[3]*odds) / (values[0]+values[1]*odds)
            continue
        y = neighbors[1]
        rest[y] *= unary
        x_odds = yield x, rest, background, depth-1
        y_odds = []
        for bit in BITS:
            pinned, restricted = pin_problem(x, bit, rest, background)
            child_odds = yield y, pinned, restricted, depth-1
            y_odds.append(child_odds)
        zero, one = conditional_masses(values, unary, x_odds, y_odds)
        result *= one / zero
    return result


def cavity_odds(root, fields, factors, depth):
    """Run the deletion tree on an explicit stack, including at very fine precision."""
    stack = [odds_requests(root, fields, factors, depth)]
    answer = None
    while stack:
        try:
            query = stack[-1].send(answer)
        except StopIteration as finished:
            answer = finished.value
            stack.pop()
            continue
        stack.append(odds_requests(*query))
        answer = None
    return answer


class JunctionDeletion(CountedPortProposal):
    def __init__(self, law, port_pins=None):
        self.law = law
        self.pins = dict(port_pins or {})
        if not self.pins.keys() <= law.fields.keys() or any(b not in BITS for b in self.pins.values()):
            raise ValueError("unknown dispersed port or nonbinary pin")
        fields = {v: F(pair[1]) / pair[0] for v, pair in law.fields.items()}
        factors = [Factor(f.ports, tuple(F(f.table[x]) for x in product(BITS, repeat=3)))
                   for f in law.junctions]
        degrees = dict.fromkeys(fields, 0)
        bound = F(0)
        spans = {v: ceil_log2(max(odds, 1 / odds)) for v, odds in fields.items()}
        for f in factors:
            width = ceil_log2(max(f.values) / min(f.values))
            for v in f.sites:
                spans[v] += width
                degrees[v] += 1
                bound = max(bound, deletion_rule(f, v)[0])
                for bit in BITS:
                    bound = max(bound, binary_bound(f.pin(v, bit).values))
        if max(degrees.values(), default=0) > 3 or 2 * bound >= 1:
            raise ValueError("the measured factor deletion bounds do not certify contraction")
        self.rate = 2 * bound
        for v, b in self.pins.items():
            fields, factors = pin_problem(v, b, fields, factors)
        self.initial, self.factors = fields, factors
        self.initial_error = F(3, 2) * len(fields) * max(spans.values(), default=0)

    def reference_word(self):
        return dict.fromkeys(self.law.ports, 0) | self.pins

    def word_probability(self, depth, word=None, rng=None):
        if word is not None and any(word[v] != b for v, b in self.pins.items()):
            raise ValueError("the supplied dispersed word contradicts a port pin")
        fields, factors = self.initial, self.factors
        result, mass = dict(self.pins), F(1)
        for v in self.initial:
            odds = cavity_odds(v, fields, factors, depth)
            one = odds / (1 + odds)
            bit = int(rng.randrange(one.denominator) < one.numerator) if word is None else word[v]
            result[v] = bit
            mass *= one if bit else 1-one
            fields, factors = pin_problem(v, bit, fields, factors)
        return result, mass
