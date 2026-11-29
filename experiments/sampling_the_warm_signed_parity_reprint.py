"""Exact full-word draws on signed parity reprints with a certified heat bath."""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, gcd
from random import SystemRandom

from parity_scores_at_five_row_junctions import thermal_table
from recovering_signed_five_row_paths import recover_printed_junctions
from winding_at_signed_five_row_junctions import complete_source_word, signed_groups


def heat_probability(q, field):
    odds = q**field
    return odds/(1+odds)


def oscillation(q, degree):
    if degree % 2:
        return (1-q)/(1+q)
    return (1-q*q)/(2*(1+q*q))


class UpdateThresholds:
    """Draw the first favorable neighbor count at which a common uniform mark returns one."""

    def __init__(self, q, degree):
        self.probabilities = tuple(heat_probability(q, degree-2*h) for h in range(degree+1))
        self.grid = 1 << 24
        self.buckets = tuple(p.numerator*self.grid//p.denominator for p in self.probabilities)

    def draw(self, rng):
        grid = self.grid
        left = rng.randrange(grid)
        low = bisect_left(self.buckets, left)
        high = bisect_right(self.buckets, left)
        while low < high:
            mid = (low+high)//2
            p = self.probabilities[mid]
            edge = p.numerator*grid
            if edge <= left*p.denominator:
                low = mid+1
            elif edge >= (left+1)*p.denominator:
                high = mid
            else:
                left = 2*left+rng.randrange(2)
                grid *= 2
        return low


def parity_surpluses(clauses):
    """Cancel opposite four-clause orbits and factor their common remaining multiplicity."""
    groups = signed_groups(clauses)
    surpluses = {}
    scale = 0
    for scope, corners in groups.items():
        counts = [set(), set()]
        for word in product((0, 1), repeat=3):
            counts[sum(word) % 2].add(corners[word])
        if any(len(values) != 1 for values in counts):
            raise ValueError(f"incomplete signed parity orbit on {scope}")
        even, odd = (values.pop() for values in counts)
        weight = odd-even
        if weight:
            surpluses[scope] = weight
            scale = gcd(scale, abs(weight))
    names = sorted({v for scope in groups for v in scope})
    rows = [(scope, int(weight < 0), abs(weight)//scale) for scope, weight in surpluses.items()]
    return names, rows, scale


class ParityHeatBath:
    """Coordinate updates on positive integer-weighted signed parity constraints."""

    def __init__(self, names, rows, q):
        self.names = tuple(names)
        self.q = F(q)
        if not self.names or len(set(self.names)) != len(self.names) or not 0 < self.q <= 1:
            raise ValueError("expected distinct names and odds between zero and one")
        position = {v: i for i, v in enumerate(self.names)}
        self.incident = [[] for _ in self.names]
        for scope, charge, weight in rows:
            if (len(scope) != 3 or len(set(scope)) != 3 or not position.keys() >= set(scope)
                    or charge not in (0, 1) or type(weight) is not int or weight < 1):
                raise ValueError("expected a proper signed row of positive integer weight")
            a, b, c = (position[v] for v in scope)
            for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
                self.incident[i].append((j, k, charge, weight))
        self.degrees = tuple(sum(entry[3] for entry in neighbors) for neighbors in self.incident)
        self.uniform = self.q == 1 or not any(self.degrees)
        self.gain = F(0)
        self.block_length = 0
        if self.uniform:
            return
        self.gain, ratio = self._certificate()
        if self.gain >= 1:
            raise ValueError("the signed incidences do not certify contraction")
        n = len(self.names)
        self.block_length = ceil(n*(ceil(2*n*ratio)).bit_length()/(1-self.gain))
        tables = {d: UpdateThresholds(self.q, d) for d in set(self.degrees)}
        self.tables = [tables[d] for d in self.degrees]

    def _certificate(self):
        caps = {d: oscillation(self.q, d) for d in set(self.degrees)}
        # The first weights price unresolved unit rows. The second price shared side-13 sites.
        unit = {d: 1/caps[d] for d in caps}
        hub = {d: (31 if d == 48 else 20 if d == 32 else 16)/caps[d] for d in caps}
        candidates = []
        for weights in (unit, hub):
            prices = {d: weights[d]*caps[d] for d in caps}
            # Group like neighbor degrees before multiplying potentially large rationals.
            worst = F(0)
            for i, neighbors in enumerate(self.incident):
                totals = Counter()
                for j, k, _, w in neighbors:
                    totals[self.degrees[j]] += w
                    totals[self.degrees[k]] += w
                outgoing = sum(count*prices[d] for d, count in totals.items())
                worst = max(worst, outgoing/weights[self.degrees[i]])
            candidates.append((worst, max(weights.values())/min(weights.values())))
        return min(candidates)

    def apply(self, state, i, threshold):
        """Update an interval word. The value -1 permits both Boolean states."""
        if threshold == 0:
            state[i] = 1
            return
        if threshold > self.degrees[i]:
            state[i] = 0
            return
        known = unresolved = 0
        for j, k, charge, weight in self.incident[i]:
            if state[j] < 0 or state[k] < 0:
                unresolved += weight
            else:
                known += weight*(charge ^ state[j] ^ state[k])
        if known >= threshold:
            state[i] = 1
        elif known+unresolved < threshold:
            state[i] = 0
        else:
            state[i] = -1

    def draw(self, rng, pins=None):
        pins = {} if pins is None else pins
        if not pins.keys() <= set(self.names) or any(v not in (0, 1) for v in pins.values()):
            raise ValueError("expected Boolean pins on raw source names")
        free = [i for i, name in enumerate(self.names) if name not in pins]
        if self.uniform or not free:
            return {v: pins[v] if v in pins else rng.randrange(2) for v in self.names}
        initial = [pins.get(v, -1) for v in self.names]
        newer = []
        while True:
            state = initial.copy()
            block = []
            for _ in range(self.block_length):
                i = free[rng.randrange(len(free))]
                mark = self.tables[i].draw(rng)
                self.apply(state, i, mark)
                block.append((i, mark))
            if -1 not in state:
                break
            newer.append(block)
        for block in reversed(newer):
            for i, mark in block:
                self.apply(state, i, mark)
        return dict(zip(self.names, state))


class WarmParityReprint:
    """Sample the received law, restoring all original private names and the common anchor."""

    def __init__(self, clauses, decorated, activity):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(activity)
        if not self.clauses or not 0 < self.t <= 1:
            raise ValueError("expected a nonempty source and rational activity in (0,1]")
        names, rows, self.multiplicity = parity_surpluses(self.clauses)
        h0, h1, h2, h3 = thermal_table(decorated, self.t)
        self.odds = h0*h2**3/(h1**3*h3)
        self.raw = ParityHeatBath(names, rows, self.odds**self.multiplicity)
        self.coordinates = None

    @classmethod
    def from_received(cls, printed, activity):
        clauses, decorated, coordinates = recover_printed_junctions(printed)
        law = cls(clauses, decorated, activity)
        law.coordinates = coordinates
        return law

    def sample_exact(self, rng=None, *, pins=None):
        rng = SystemRandom() if rng is None else rng
        word = complete_source_word(self.clauses, self.decorated, self.t, self.raw.draw(rng, pins), rng)
        if self.coordinates is None:
            return word
        return {abs(v): word[i] ^ (v < 0) for i, v in self.coordinates.items()}
