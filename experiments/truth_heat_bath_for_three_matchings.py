"""One complete truth-variable update with the clause-choice and padding bits summed."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
from random import Random, SystemRandom

from passive_packet_perfect_sample import weighted_index
from reading_one_affine_path_syndrome import truth
from three_binary_matchings_on_the_path import accepts, encode, matchings


class TruthHeatBath:
    def __init__(self, rows, odds):
        self.rows = tuple(tuple(row) for row in rows)
        if not self.rows or any(len(row) != 3 or not all(row) for row in self.rows):
            raise ValueError("expected a nonempty list of signed ternary rows")
        odds = F(odds)
        if not 0 < odds < 1:
            raise ValueError("the homogeneous odd-to-even odds must lie in (0,1)")
        self.penalty = odds**4
        self.p, self.q = self.penalty.as_integer_ratio()
        self.incident = defaultdict(list)
        for j, row in enumerate(self.rows):
            for v in sorted({abs(lit) for lit in row}):
                self.incident[v].append(j)
        self.variables = sorted(self.incident)

    def weights(self, row, word):
        return self.p+self.q*sum(truth(lit, word) for lit in row)

    def weight(self, word):
        return prod(self.weights(row, word) for row in self.rows)

    def loss(self, word):
        return sum(all(not truth(lit, word) for lit in row) for row in self.rows)

    def alternatives(self, word, variable):
        bit = 1 << (variable-1)
        return tuple(prod(self.weights(self.rows[j], x) for j in self.incident[variable])
                     for x in (word & ~bit, word | bit))

    def step(self, word, rng):
        v = rng.choice(self.variables)
        value = weighted_index(self.alternatives(word, v), rng)
        bit = 1 << (v-1)
        return (word & ~bit) | (value << (v-1))

    def run(self, steps, rng=None):
        if steps < 0:
            raise ValueError("the update count must be nonnegative")
        rng = SystemRandom() if rng is None else rng
        word = sum(rng.randrange(2) << (v-1) for v in self.variables)
        for _ in range(steps):
            word = self.step(word, rng)
        return word


def signed_packet(a, b, c):
    rows = []
    for corner in range(8):
        row = tuple(-v if corner >> j & 1 else v for j, v in enumerate((a, b, c)))
        rows.extend([row]*(2, 1, 8, 0)[corner.bit_count()])
    return rows


def complete_counts(n, q):
    bath = TruthHeatBath(signed_packet(1, 2, 3), q)
    local = tuple(bath.weight((1 << j)-1) for j in range(4))
    return [prod(val**(comb(k, j)*comb(n-k, 3-j)) for j, val in enumerate(local)) for k in range(n+1)]



def last_touch_checks():
    rows = [(1, -2, 3), (-4, 5, -6), (1, 3, -6), (-2, 3, 5)]
    bath = TruthHeatBath(rows, F(1, 2))
    weights = {}
    for word in range(64):
        for site in range(1, 7):
            a, b = bath.alternatives(word, site)
            weights[word, site] = (F(a, 6*(a+b)), F(b, 6*(a+b)))
    joint = {word for word in range(64) if all(not truth(v, word) for row in rows[:2] for v in row)}
    u = bath.penalty/(1+2*bath.penalty)
    checks = 0
    for initial in (0, 21, 42, 63):
        masses = {initial: F(1)}
        for t in range(1, 7):
            following = defaultdict(F)
            for word, mass in masses.items():
                for site in range(1, 7):
                    bit = 1 << (site-1)
                    a, b = weights[word, site]
                    following[word & ~bit] += mass*a
                    following[word | bit] += mass*b
            masses = following
            p = u+(1-u)*F(1, 2)**t
            assert sum(masses.values()) == 1 and sum(masses[x] for x in joint) <= p*p
            checks += 1
    return checks


def checks():
    covered = scored = transitions = schedules = 0
    for flips in product(range(8), repeat=2):
        rows = [tuple(-v if c >> j & 1 else v for j, v in enumerate((1, 2, 3))) for c in flips]
        rounds = matchings(rows)
        bath = TruthHeatBath(rows, F(1, 3))
        for word in range(8):
            scalar = F(0)
            for selected in product((None, 0, 1, 2), repeat=2):
                if any(j is not None and not truth(row[j], word) for j, row in zip(selected, rows)):
                    continue
                emitted = encode(rows, word, selected)
                assert all(accepts(layer, emitted) for layer in rounds)
                scalar += F(1, 3)**(emitted.bit_count()-26*len(rows))
                covered += 1
            assert scalar == F(bath.weight(word), bath.q**len(rows))
            scored += 1
    sample = Random(18313)
    for n in (3, 5, 8):
        rows = [row for a, b, c in combinations(range(1, n+1), 3) for row in signed_packet(a, b, c)]
        bath = TruthHeatBath(rows, F(1, 2))
        masses = complete_counts(n, F(1, 2))
        # A direct microscopic sum on each two-row control fixes the native choice multiplicities.
        for word in range(1 << n):
            k = word.bit_count()
            assert bath.weight(word) == masses[k]
            assert bath.loss(word) == 2*comb(n-k, 3)+k*comb(n-k, 2)+8*comb(k, 2)*(n-k)
            for v in (1, n):
                count = (word & ~(1 << (v-1))).bit_count()
                stay, change = bath.alternatives(word, v)
                assert masses[count]*change == masses[count+1]*stay
                transitions += 1
        for _ in range(8):
            x = bath.run(6, sample)
            assert 0 <= x < 1 << n
            schedules += 1
    # Exact last-touch schedule on disjoint unary positions within proper triples.
    for n in (6, 9, 12):
        for j in range(1, n//3+1):
            for horizon in (1, 2, n):
                assert F(n-3*j, n)**horizon <= F(n-3, n)**(j*horizon)
    return covered, scored, transitions, schedules


if __name__ == '__main__':
    print("legal matching words, literal marginal weights, heat-bath flows, fair trajectories:", *checks())
    print("exact last-touch joint probabilities:", last_touch_checks())
