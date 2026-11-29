"""Full five-row draws and deterministic relative counts from sparse backward heat-bath reads."""

from collections import Counter
from copy import copy
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from random import SystemRandom

from paired_winding_at_native_junctions import as_index
from perfect_fano_winding import exact_choice
from three_junction_winding_on_five_external_bits import scaled_signature
from winding_at_signed_five_row_junctions import BITS, COLD, TRIPLES, complete_source_word, signed_groups, thermal_table


QUEUE_WEIGHT = F(65, 64)
TIME_WEIGHT = F(4097, 4096)
MOMENT_PAIRS = ((QUEUE_WEIGHT, TIME_WEIGHT), (F(8193, 8192), F(262145, 262144)))


def probability(odds):
    return odds / (1 + odds)


def bernoulli(p, rng):
    return int(rng.randrange(p.denominator) < p.numerator)


@lru_cache(maxsize=1024)
def odds_on_scope(table, site, pins):
    """Restrict the local odds to precisely the coordinates that can change them."""
    free = tuple(j for j in range(3) if j != site and pins[j] is None)
    ratios = {}
    for bits in product(BITS, repeat=len(free)):
        word = list(pins)
        for j, bit in zip(free, bits):
            word[j] = bit
        word[site] = 0
        zero = table[as_index(word)]
        word[site] = 1
        ratios[bits] = F(table[as_index(word)], zero)
    essential = tuple(k for k in range(len(free))
                      if any(ratios[x] != ratios[x[:k] + (1-x[k],) + x[k+1:]] for x in ratios))
    small = {tuple(x[k] for k in essential): w for x, w in ratios.items()}
    return tuple(free[k] for k in essential), tuple(small[x] for x in sorted(small))


@dataclass(frozen=True)
class SiteUpdate:
    neighbors: tuple
    factors: tuple
    fixed_odds: F
    low: F
    high: F

    def one(self, bits):
        odds = self.fixed_odds
        for indices, table in self.factors:
            odds *= table[as_index(bits[j] for j in indices)]
        return probability(odds)

    def branches(self):
        return ((1, self.low), (0, 1-self.high), (None, self.high-self.low))

    def ambiguous_one(self, bits):
        return (self.one(bits)-self.low) / (self.high-self.low)

    @classmethod
    def from_terms(cls, terms):
        neighbors = tuple(sorted({j for names, _ in terms for j in names}))
        locations = {j: k for k, j in enumerate(neighbors)}
        fixed = prod((table[0] for names, table in terms if not names), start=F(1))
        factors = tuple((tuple(locations[j] for j in names), table) for names, table in terms if names)
        low = probability(fixed * prod(min(table) for _, table in factors))
        high = probability(fixed * prod(max(table) for _, table in factors))
        update = cls(neighbors, factors, fixed, low, high)
        # Resolving overlaps here is optional. Larger neighborhoods always use
        # the polynomial product envelope, including when their degree grows.
        if len(neighbors) <= 6 and sum(len(names) for names, _ in terms) > len(neighbors):
            values = [update.one(bits) for bits in product(BITS, repeat=len(neighbors))]
            update = cls(neighbors, factors, fixed, min(values), max(values))
        return update


class NativeSourceHeatBath:
    def __init__(self, clauses, decorated=False, pins=None, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(t)
        if not self.clauses or not 0 < self.t < 1:
            raise ValueError("expected a nonempty source and activity in (0,1)")
        groups = signed_groups(self.clauses)
        self.names = tuple(sorted({v for scope in groups for v in scope}))
        self.index = {v: j for j, v in enumerate(self.names)}
        self.factors = []
        scales = Counter()
        hs = thermal_table(self.decorated, self.t)
        for names, counts in groups.items():
            table, scale = scaled_signature(tuple(counts[x] for x in TRIPLES), hs)
            self.factors.append((tuple(self.index[v] for v in names), table))
            scales[scale] += 1
        self.scale = (1 << (len(self.clauses)+1)) * prod(s**k for s, k in scales.items())
        self.pins = {}
        self._restrict(pins or {})

    def _restrict(self, extra):
        if any(v not in self.index or b not in BITS or self.pins.get(v, b) != b for v, b in extra.items()):
            raise ValueError("expected compatible Boolean pins on named source sites")
        self.pins = self.pins | dict(extra)
        terms = [[] for _ in self.names]
        for scope, table in self.factors:
            pins = tuple(self.pins.get(self.names[i]) for i in scope)
            for j, i in enumerate(scope):
                if pins[j] is None:
                    positions, ratios = odds_on_scope(table, j, pins)
                    terms[i].append((tuple(scope[k] for k in positions), ratios))
        self.updates = tuple(SiteUpdate.from_terms(t) for t in terms)

    def with_pins(self, extra):
        model = copy(self)
        model._restrict(extra)
        return model

    def source_mass(self, word):
        if set(word) != set(self.names) or any(b not in BITS for b in word.values()):
            raise ValueError("expected one Boolean value per named source")
        if any(word[v] != b for v, b in self.pins.items()):
            return F(0)
        return self.scale * prod(table[as_index(word[self.names[i]] for i in scope)]
                                 for scope, table in self.factors)

    def mean_reads(self):
        return max(len(u.neighbors)*(u.high-u.low) for u in self.updates)

    def _moment_pair(self):
        for a, b in MOMENT_PAIRS:
            if all(b*(1+(u.high-u.low)*(a**len(u.neighbors)-1)) <= a for u in self.updates):
                return a, b
        return None

    def counting_certificate(self):
        return self._moment_pair() is not None

    def _previous(self, time, parents):
        return tuple(time - 1 - ((time - 1 - j) % len(self.names)) for j in parents)

    def sample_sources(self, rng=None):
        if self.mean_reads() >= 1:
            raise ValueError("the certified mean number of backward reads reaches one")
        rng = SystemRandom() if rng is None else rng
        roots = {i for i, v in enumerate(self.names) if v not in self.pins}
        pending, history = set(roots), []
        while pending:
            time = max(pending)
            pending.remove(time)
            update = self.updates[time % len(self.names)]
            marks, masses = zip(*update.branches())
            mark = exact_choice(marks, masses, rng)
            parents = self._previous(time, update.neighbors) if mark is None else ()
            pending.update(parents)
            history.append((time, parents, mark))
        values = {}
        for time, parents, mark in reversed(history):
            if mark is None:
                update = self.updates[time % len(self.names)]
                mark = bernoulli(update.ambiguous_one(tuple(values[p] for p in parents)), rng)
            values[time] = mark
        return self.pins | {self.names[i]: values[i] for i in roots}

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        return complete_source_word(self.clauses, self.decorated, self.t, self.sample_sources(rng), rng)

    def _history_one(self, history):
        """Average the remaining coins once per distinct write on a fixed dependency graph."""
        root = history[0][0]
        ambiguous = sum(mark is None for _, _, mark in history)
        total = F(0)
        for choices in product(BITS, repeat=ambiguous):
            coins, values, mass = iter(choices), {}, F(1)
            for time, parents, mark in reversed(history):
                if mark is None:
                    update = self.updates[time % len(self.names)]
                    p = update.ambiguous_one(tuple(values[x] for x in parents))
                    mark = next(coins)
                    mass *= p if mark else 1-p
                values[time] = mark
            if values[root]:
                total += mass
        return total

    def marginal_interval(self, site, max_writes, discard=F(0)):
        """Credit only completed histories. No table indexed by the entire neighborhood is built."""
        if site not in self.index or not isinstance(max_writes, int) or max_writes < 0 or not 0 <= discard < 1:
            raise ValueError("invalid source site, write cap or discarded branch mass")
        if site in self.pins:
            return F(self.pins[site]), F(self.pins[site])
        if max_writes == 0:
            return F(0), F(1)
        settled = [F(0), F(0)]
        stack = [((self.index[site],), (), F(1))]
        while stack:
            pending, history, mass = stack.pop()
            time = pending[-1]
            update = self.updates[time % len(self.names)]
            for mark, chance in update.branches():
                if chance == 0 or chance <= discard / 3:
                    continue
                parents = self._previous(time, update.neighbors) if mark is None else ()
                remaining = tuple(sorted(set(pending[:-1]).union(parents)))
                if len(history) + 1 + len(remaining) > max_writes:
                    continue
                extended = history + ((time, parents, mark),)
                if remaining:
                    stack.append((remaining, extended, mass*chance))
                else:
                    p = self._history_one(extended)
                    settled[0] += mass*chance*(1-p)
                    settled[1] += mass*chance*p
        return settled[1], 1-settled[0]

    def _marginal(self, site, tolerance, moment_pair):
        cap = 1
        a, b = moment_pair
        while True:
            low, high = self.marginal_interval(site, cap, tolerance/(2*cap))
            if high-low <= tolerance:
                return low, high
            if a <= tolerance/2 * b**cap:
                raise ArithmeticError("unsettled mass exceeds the certified history tail")
            cap *= 2

    def partition_interval(self, epsilon):
        """Deterministic fully polynomial relative enclosure under the exponential read certificate."""
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative accuracy must belong to (0,1]")
        moment_pair = self._moment_pair()
        if moment_pair is None:
            raise ValueError("the backward history fails its exponential moment certificate")
        free = [v for v in self.names if v not in self.pins]
        tolerance = epsilon / (8*max(1, len(free)))
        model = self
        lower = upper = F(1)
        for v in free:
            a, b = model._marginal(v, tolerance, moment_pair)
            bit = int(a+b >= 1)
            if not bit:
                a, b = 1-b, 1-a
            lower *= a
            upper *= b
            model = model.with_pins({v: bit})
        mass = self.source_mass(model.pins)
        return mass/upper, mass/lower
