"""Check old-word phase gains, the physical seam, locality and the rare correction."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, isqrt, prod
from random import Random

from check_padded_xor_physical_completion import finite_body, literal_rows
from check_physical_gate_graph import holds
from interior_selector_marginal import bridge, mul, private, trace_chain
from known_parent_xor_gas import BITS, WeightedGas
from padded_old_marginals import corrected_draw, corrected_sampler, make_pair, phase_score, required_clearance


def contradictory_cycle(k):
    return [c for i in range(1, k+1) for c in ((i,), (-i,), (i, 1+i % k, -(1+i % k)))]


def physical_gains():
    fixture = finite_body(0)
    located = list(zip(fixture.stage.base.letters, literal_rows(fixture)))
    old = [r for (g, _), r in located if g in (1, 2, 4, 5)]
    added = [r for (g, _), r in located if g in (0, 3)]
    cases, atoms = [], 0

    @cache
    def table(c, probe, shift):
        return mul(private(c, probe), bridge(1, shift))

    for rows in (old, old[:3]+added+old[3:]):
        names = sorted({abs(v) for r in rows for v in r}-{1, 3})
        counts = [[0, 0] for _ in BITS]
        for x, b in product(BITS, repeat=2):
            for w in product(BITS, repeat=len(names)):
                bits = dict(zip(names, w)) | {1: x, 3: b}
                counts[x][b] += trace_chain([table(holds(r, bits), len(r) == 1, j == 0)
                                             for j, r in enumerate(rows)])
                atoms += 1
            counts[x][b], rem = divmod(counts[x][b], 3**len(rows))
            assert rem == 0
        cases.append(counts)
    old, padded = cases
    ratios = [[F(padded[x][b], old[x][b]) for b in BITS] for x in BITS]
    normalizer = F(sum(map(sum, padded)), sum(map(sum, old)))
    normalized = [F(sum(padded[x]), sum(old[x])) / normalizer for x in BITS]
    assert normalized[0] < 1 < normalized[1]
    assert ratios[0][0] > ratios[1][0] and ratios[0][1] < ratios[1][1]
    return atoms, [float(z) for z in normalized]


def check_layout():
    rng = Random(14189)
    sites = activities = 0
    for k, q, s in ((16, 14, 2), (32, None, None)):
        src = contradictory_cycle(k)
        pair = make_pair(src, 1, 1, selector_side=q, padding_side=s)
        assert pair.clearance >= 1
        assert len(pair.selector_ids) <= 16*len(src)
        assert pair.padded_rows[:len(pair.bare_rows)] == pair.bare_rows
        n = pair.new_vertices
        assert s is not None or n == (len(src)+1).bit_length()**2
        for padded in BITS:
            levels = pair.row_levels if padded else pair.row_levels[:len(pair.bare_rows)]
            assert all(abs(levels[j]-levels[j-1]) <= 1 for j in range(len(levels)))
        word = {v: rng.randrange(2) for v in pair.old_ids}
        bare = pair.clamped(word, 2, False).stage
        extended = pair.clamped(word, 2).stage
        size = len(pair.selector_ids)
        seam = size+len(pair.bare_rows)-1
        surviving = frozenset(range(seam))-pair.new_sites
        for stage in (bare, extended):
            levels = pair.levels+pair.row_levels[:len(stage.base.letters)]
            for v, d in enumerate(levels):
                assert all(abs(d-levels[u]) <= 2 for u in stage.port(v))
            sites += len(levels)
        assert all(bare.port(v) & surviving == extended.port(v) & surviving for v in surviving)
        for b in BITS:
            for choices in ((min(surviving),), (seam-1,), tuple(rng.sample(sorted(surviving), 2))):
                c = frozenset(choices)
                assert bare.activity(b, c) == extended.activity(b, c)
                activities += 1
        assert required_clearance(n) >= 3
    return sites, activities


def locality():
    # Use the production insertion recursion and exhaust the full abstract gas.
    m = 11
    port = [frozenset(u for u in (j-1, j+1) if 0 <= u < m) for j in range(m)]
    rate = F(1, 96)
    core = (0, 1)
    index = range(m)
    vals = {}
    checks = 0
    for insert, exterior in product(BITS, repeat=2):
        def activity(c):
            if 0 in c and not insert:
                return F(0)
            value = rate**len(c)/(1+len(c))
            if 1 in c and insert:
                value /= 2
            if 8 in c and exterior:
                value /= 3
            return value

        gas = WeightedGas(port, [rate]*m, activity, None)
        z = 0
        for mask in product(BITS, repeat=m):
            pieces = []
            for j in index:
                if mask[j]:
                    if not j or not mask[j-1]:
                        pieces.append(set())
                    pieces[-1].add(j)
            z += prod(activity(c) for c in pieces)
        graph = gas.host
        ratios = []
        for v in core:
            ratios.append(gas.ratio(graph, v, 5))
            graph = graph-{v}
        vals[insert, exterior] = z, ratios
        checks += 1 << m
    for insert in BITS:
        assert vals[insert, 0][1] == vals[insert, 1][1]
    cross = vals[1, 1][0]*vals[0, 0][0] / (vals[0, 1][0]*vals[1, 0][0])
    assert cross != 1 and abs(cross-1) < F(1, 10**10)
    return checks


def phase_counts(k, n, selectors, lam):
    U = [], []
    for j in range(k+1):
        U[0].append((1+lam)**selectors * lam**j * (1+lam**2)**k)
        U[1].append(2**selectors * (2*lam)**k)
    e = 4*n-4*isqrt(n)+1
    gain = (2/(1+lam))**n*((1+lam)/(1+lam**2))**e
    return U, (1, gain)


def isolated_checks():
    tests = 0
    for k in (4, 8, 17, 37):
        n = (3*k+1).bit_length()**2
        U, gain = phase_counts(k, n, 4*k+3, F(1, 2**96))
        sums = [sum(comb(k, j)*r for j, r in enumerate(chart)) for chart in U]
        tilted = sum(g*z for g, z in zip(gain, sums))
        for j in (0, k):
            ratio = (U[0][j]+gain[1]*U[1][j])*sum(sums) / ((U[0][j]+U[1][j])*tilted)
            if j == 0:
                assert F(9, 10) < ratio < F(11, 10)
            else:
                assert ratio >= 2**(n-2)
            tests += 1
        old = [z/sum(sums) for z in sums]
        new = [g*z/tilted for g, z in zip(gain, sums)]
        assert sum(b*b/a for a, b in zip(old, new)) < F(101, 100)
        assert new[1] <= F(1, 2**k)
    return tests


def corrected_law():
    # Exhaust a genuine call's random choices, including the rare enumerating branch.
    class Script:
        def __init__(self, choices):
            self.choices = iter(choices)

        def randrange(self, bound):
            r = next(self.choices)
            assert 0 <= r < bound
            return r

    masses = Counter()
    scores = Counter()
    for ordinary in BITS:
        for i, j in product(range(2), range(5)):
            def score(word):
                scores[ordinary] += 1
                return (2, 3)[word[1]]
            word = corrected_draw((1,), lambda rng: {1: 0}, score, Script((ordinary, i, j)))
            masses[word[1]] += 1
    assert masses == {0: 14, 1: 6} and scores == {0: 20}
    return sum(masses.values())


def physical_scores():
    # With one selector the conservative cap correction is one half in both words.
    actual, scores = [], []
    for x in BITS:
        body = finite_body(x)
        rows = literal_rows(body)
        stage, ring = body.stage, body.stage.base
        tables = {(c, p, d): mul(private(c, p), bridge(ring.spacer, d)) for c, p, d in product(BITS, repeat=3)}
        total = 0
        for rest in product(BITS, repeat=8):
            bits = dict(zip((2, 4, 5, 6, 7, 8, 9, 10), rest)) | {1: x, 3: 1}
            total += trace_chain([tables[holds(row, bits), len(row) == 1, j == ring.demand_after]
                                  for j, row in enumerate(rows)])
        actual.append(total // 3**len(rows))
        scores.append(phase_score(stage, 1))
    for a, z in zip(actual, scores):
        ratio = F(z*sum(actual), a*sum(scores))
        assert F(999, 1000) < ratio < F(1001, 1000)

    class TestPair:
        old_ids = (1,)

        @staticmethod
        def clamped(word, spacer):
            assert spacer == 2
            return finite_body(word[1])

    draw = corrected_sampler(TestPair(), 2, lambda rng: {1: 0})
    rng = Random(14223)
    samples = [draw(rng)[1] for _ in range(24)]
    assert set(samples) == set(BITS)
    return len(samples)


if __name__ == "__main__":
    atoms, ratios = physical_gains()
    print(f"{atoms} native Boolean masses; normalized atom ratios {ratios}", flush=True)
    hosts, terms = check_layout()
    print(f"{hosts} host levels, {terms} exact coefficients after seam deletion", flush=True)
    print(f"{locality()} rational gas supports, {isolated_checks()} extremal old atoms, "
          f"{corrected_law()} complete correction traces, {physical_scores()} scored draws")
