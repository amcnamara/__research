"""Exercise hidden-scope recovery on observed guard words and on actual clamped native masses."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber, integrated_guard_wire, sparse_order
from check_sampling_the_full_weighted_guard_cover import literal_clause, literal_trace
from coherent_named_orientations_on_guarded_covers import PairedDictionary, flat_paired_cover
from learning_signed_clauses_from_binary_guard_words import (
    learn_from_atom_scores, learn_guard_rows, read_signed_rows, read_single_clause_defects)
from local_terms_on_guarded_matching_covers import opposed_literal_word, source_clauses
from sampling_the_full_weighted_guard_cover import Elimination, NativeGuard, weighted_index


def canonical(rows):
    return tuple(tuple(sorted(row, key=abs)) for row in rows)


def loss(rows, word):
    return sum(not any(bool((word >> (abs(x)-1)) & 1) == (x > 0) for x in row) for row in rows)


def compact(weights):
    """A common dyadic scaling with relative downward error at most 2^-24 per entry."""
    shift = max(0, min(w.bit_length() for w in weights.values())-25)
    return {word: w >> shift for word, w in weights.items()}


def disjoint_body(row):
    wire = integrated_guard_wire(256)
    lane = [[sum(wire[a][y]*wire[y][a]*wire[a][g] for a in (0, 1)) for y in (0, 1)]
            for g in (0, 1)]
    signs = tuple(int(x < 0) for x in row)
    body = {}
    for guards in product((0, 1), repeat=4):
        *variables, clause = guards
        value = sum(literal_clause(signs, (clause, *y), 256)
                    * prod(lane[g][bit] for g, bit in zip(variables, y, strict=True))
                    for y in product((0, 1), repeat=3))
        body[guards] = value << (256*clause)
    return body


def disjoint_histogram(rows):
    """Compute the original mass at every word, with separate 24-bit relative enclosures."""
    n = 3*len(rows)
    size = n+len(rows)
    assert sorted(abs(v) for row in rows for v in row) == list(range(1, n+1))
    w = integrated_guard_wire(256)
    ring = compact({r: w[0][0]**(size-2*r)*(w[0][1]*w[1][0])**r for r in range(size//2+1)})
    bodies = [compact(disjoint_body(row)) for row in rows]
    sites = [tuple(abs(lit)-1 for lit in row)+(n+j,) for j,row in enumerate(rows)]
    weights = {}
    full = (1 << size)-1
    for x in range(full+1):
        shifted = (x >> 1) | ((x & 1) << (size-1))
        transitions = (x ^ shifted).bit_count()//2
        weights[x] = ring[transitions] * prod(body[tuple((x >> i)&1 for i in group)]
                                              for body,group in zip(bodies, sites, strict=True))
    return compact(weights)


class ZeroEvents:
    """Prefix-free subset sums of a detached histogram, used to exercise all sparse contexts."""
    def __init__(self, histogram, size):
        self.full = (1 << size)-1
        self.mass = [histogram.get(x, 0) for x in range(self.full+1)]
        for v in range(size):
            step = 1 << v
            for base in range(0, self.full+1, 2*step):
                for x in range(base, base+step):
                    self.mass[x+step] += self.mass[x]
        self.calls = 0
        self.free = set()

    def read(self, v, z, zeros):
        self.calls += 1
        self.free.add(self.full.bit_count()-zeros.bit_count()-2)
        variables, clauses = 1 << v, 1 << z
        allowed = self.full ^ zeros
        total = self.mass[allowed]
        v0 = self.mass[allowed ^ variables]
        z0 = self.mass[allowed ^ clauses]
        both0 = self.mass[allowed ^ variables ^ clauses]
        return both0, v0-both0, z0-both0, total-v0-z0+both0


def population_reads():
    rows = ((1, -2, -3), (-1, 2, -4))
    n = 4
    exact = {x: literal_trace(rows, n, 256, guard_word=x)[0] for x in range(64)}
    assert learn_guard_rows(n, len(rows), 2, compact(exact)) == canonical(rows)
    rng = Random(188756)
    weights = tuple(exact.values())
    samples = Counter(weighted_index(weights, rng) for _ in range(64))
    assert samples == {63: 64} and learn_guard_rows(n, len(rows), 2, samples) is None
    # The finite empirical failure has a measurable probability at the original temperature.
    assert (sum(weights)-weights[-1]) * (1 << 240) < sum(weights)
    return len(exact), sum(samples.values()), len(samples)


def sparse_experiment():
    small = ((-1, 3, -2),)
    short = disjoint_histogram(small)
    truth = {x: literal_trace(small, 3, 256, guard_word=x)[0] for x in range(16)}
    for x, weight in truth.items():
        assert abs(Fraction(short[x]*truth[0], short[0]*weight)-1) < Fraction(1, 1 << 20)
    rows = ((4, -9, 1), (-7, 5, 10), (-12, 3, -6), (11, -2, 8))
    h = disjoint_histogram(rows)
    events = ZeroEvents(h, 16)
    learned = read_signed_rows(12, 4, 1, events.read)
    assert learned == canonical(rows)
    assert min(events.free) >= 2 and events.calls > 48
    word = opposed_literal_word(learned, 12)
    assert word is not None and loss(rows, word) == 0
    return len(truth), len(h), events.calls, sorted(events.free), word


def planted_score_experiment():
    rng = Random(84277)
    cover = PairedDictionary(flat_paired_cover(2),
                             [rng.sample(range(2), 2) for _ in range(3)],
                             [rng.sample(range(2), 2) for _ in range(16)])
    original = source_clauses(cover.actual_cover(5))
    switches = rng.getrandbits(6)
    rows = [tuple(-x if (switches >> (abs(x)-1)) & 1 else x for x in row) for row in original]
    rng.shuffle(rows)
    n, m = 6, len(rows)
    native = NativeGuard(rows, n, 256)
    guard = GuardFiber(native, 0)
    order = sparse_order(guard.graph, set())
    queries = [0]+[1 << i for i in range(n+m)]
    queries += [(1 << v) | (1 << (n+j)) for v in range(n) for j in range(m)]
    weights = {}
    for x in queries:
        fiber = GuardFiber(native, x)
        plan = Elimination(fiber.tables, order, 18)
        lo, hi = plan.integer_bounds()
        assert 100000*hi <= 100001*lo
        weights[x] = lo
    counts = compact(weights)
    distorted = {x: w*(1024+rng.choice((-1, 1))) for x,w in counts.items()}
    assert len(distorted) == 1+n+m+n*m
    # Under this degree bound the finite native print fits inside the permitted context.
    decoded = learn_guard_rows(n, m, 16, distorted)
    assert learn_from_atom_scores(n, m, 16, distorted.__getitem__) == decoded == canonical(rows)
    word = opposed_literal_word(decoded, n)
    assert word is not None and loss(rows, word) == 0
    return len(queries), 3*m, n*m-3*m, word, loss(rows, word)


def likelihood_controls():
    rows = ((1, -2, 3),)
    base = NativeGuard(rows, 3, 256)
    rng = Random(6882)
    cases = 0
    for i in range(3):
        switched = tuple(-x if k == i else x for k,x in enumerate(rows[0]))
        other = NativeGuard((switched,), 3, 256)
        for _ in range(12):
            w = sum(rng.randrange(2) << v for v in base.factors.source.shared)
            choices = tuple(rng.randrange(3) for _ in base.contacts)
            assert abs(other.energy(w, choices)-base.energy(w, choices)) == 1
            cases += 1
    distributions = []
    linear = []
    saved = 0
    palette = 2**18 * 3**26
    assert palette < 2**60
    for signs in range(8):
        row = tuple((1-2*((signs >> i)&1))*(i+1) for i in range(3))
        h = [literal_trace((row,), 3, 256, guard_word=x)[0] for x in range(16)]
        distributions.append(tuple(Fraction(w, sum(h)) for w in h))
        # The coefficient field is wider than the whole register palette. No carries.
        ceiling = NativeGuard((row,), 3, 256).ceiling
        assert [w >> (256*ceiling) for w in h] == [0]*15+[12]
        first = [(w >> (256*(ceiling-1))) % (1 << 256) for w in h[:15]]
        direct = [1]
        for word in range(1,15):
            shifted = (word >> 1) | ((word & 1) << 3)
            cost_one = (word ^ shifted).bit_count() == 2 and bool(word & 8)
            choices = sum((raw ^ signs).bit_count() for raw in range(8) if raw & ~word == 0)
            direct.append(2*choices if cost_one else 0)
        assert first == direct
        assert first[0] == 1 and 29 <= sum(first) <= 75
        assert [first[15 ^ (1 << i)] for i in range(3)] == [8*(1+((signs>>i)&1)) for i in range(3)]
        linear.append(tuple(first)+(-sum(first),))
        rare = tuple(h[:15])
        labels = Counter(weighted_index(rare, rng) for _ in range(8192))
        assert read_single_clause_defects(labels) == row
        saved += sum(labels.values())
    assert sum(abs(x-y) for x,y in zip(linear[1], linear[2], strict=True)) == 24
    assert sum(abs(x-y) for x,y in zip(distributions[1], distributions[2], strict=True))*(1<<256) < Fraction(9,4)
    costs = []
    # Full posterior for all eight signings and one or two physical guard samples on this test.
    for word in ((0,), (3, 7), (0, 15), (15, 15)):
        likelihoods = [prod(p[x] for x in word) for p in distributions]
        maximum = max(likelihoods) / sum(likelihoods)
        r = 1 << (512*len(word))
        assert maximum <= Fraction(r, 1+r)**3
        costs.append(round(float(maximum), 6))
    return cases, costs, saved


if __name__ == "__main__":
    print("two hidden rows, exact population and number of distinct words in 64 iid draws",
          population_reads(), flush=True)
    print("detached disjoint law, context tests, numbers of unread bits and checked old word",
          sparse_experiment(), flush=True)
    print("positive native score reads, true and absent incidences, old word and original loss",
          planted_score_experiment(), flush=True)
    print("actual single-sign energy changes and finite posterior maximum probabilities",
          likelihood_controls(), flush=True)
