"""Learn one ordered sign diagram from the raw threshold and sample its Walsh law."""
from collections import Counter
from fractions import Fraction as F
from math import ceil
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import source, bad, CASES
from sampling_a_prefix_through_shared_coherent_memory import original_scores
from sampling_a_fixed_threshold_of_dependent_public_characters import Threshold, law, tv, actual
from quantum_source_fingerprint import fwht


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for j in range(len(v)):
            if v[j]:
                if j in basis:
                    v = [x-v[j]*y for x, y in zip(v, basis[j])]
                else:
                    basis[j] = [x/v[j] for x in v]
                    break
    return len(basis)


def polar(m, squares, fields, offset, positive=True):
    """Producer only. The reader receives just the bias, fields and pair weights."""
    assert all(len(a) == m for _, a in squares) and len(fields) == m
    c = offset + sum(sign*sum(x*x for x in a) for sign, a in squares)
    h = tuple(tuple(0 if i == j else 2*sum(sign*a[i]*a[j] for sign, a in squares)
                    for j in range(m)) for i in range(m))
    return Quadratic(h, fields, c, positive)


class Quadratic:
    def __init__(self, h, fields, offset, positive=True):
        self.h, self.b, self.c = tuple(tuple(row) for row in h), tuple(fields), offset
        self.n = n = len(fields)
        assert len(self.h) == n and all(len(row) == n for row in self.h)
        assert all(h[j][i] == h[i][j] for i in range(n) for j in range(i))
        assert all(not h[j][j] for j in range(n))
        self.width = max(rank([row[j:] for row in self.h[:j]]) for j in range(n+1))
        self.zero = 0 if positive else 1
        self.calls = 0
        self.cache = {}

    def score(self, x):
        a = [1-2*((x >> j) & 1) for j in range(self.n)]
        return self.c+sum(t*(self.b[i]+sum(a[j]*self.h[i][j] for j in range(i)))
                          for i, t in enumerate(a))

    def __call__(self, x):
        self.calls += 1
        if x not in self.cache:
            self.cache[x] = 1 if self.score(x) >= self.zero else -1
        return self.cache[x]


def budget(n, epsilon):
    assert 0 < epsilon <= 1
    eta = F(epsilon)/2
    rho = F(epsilon)**2/(16*n)
    h = 0
    while eta*(1 << h) < 1:
        h += 1
    return ceil((3*n+h)/rho)


def independent_panels(n, count, rng, exact_small):
    for depth in range(1, n+1):
        d = n-depth
        if exact_small and 1 << d <= count:
            yield range(0, 1 << n, 1 << depth)
        else:
            yield tuple(sorted({rng.getrandbits(d) << depth for _ in range(count)}))


class Diagram:
    # The earlier integer Gram reader, now on the original m independent axes.
    branch, unrank, sign = Threshold.branch, Threshold.unrank, Threshold.sign

    def __init__(self, n, sign, panels, *, max_width=None):
        self.cols = tuple(1 << i for i in range(n))
        self.size = 1 << (2*n)
        prefixes = [0]
        self.layers, self.widths = [], []
        self.tests = 0
        for j, sample in enumerate(panels):
            assert sample and all((s & ((2 << j)-1)) == 0 and s < 1 << n for s in sample)
            items, reps, ids = {}, [], []
            for b in (0, 1):
                for old in prefixes:
                    x = old | (b << j)
                    key = bytes(sign(x | s) > 0 for s in sample)
                    self.tests += len(sample)
                    if key not in items:
                        items[key] = len(reps)
                        reps.append(x)
                    ids.append(items[key])
            w = len(prefixes)
            self.layers.append(list(zip(ids[:w], ids[w:])))
            self.widths.append(len(reps))
            prefixes = reps
            if max_width and len(reps) > max_width:
                raise ValueError("width bound exceeded")
        assert len(self.layers) == n
        self.output = [sign(i) for i in prefixes]
        self.gram = [None]*(n+1)
        self.gram[n] = [[v*w for v in self.output] for w in self.output]
        for j in reversed(range(n)):
            p, g = self.layers[j], self.gram[j+1]
            self.gram[j] = [[g[a][c]+g[b][d] for c, d in p] for a, b in p]
        assert self.gram[0] == [[1 << n]]


def intervals(d, signs, rng):
    a = fwht(signs)
    n = len(d.cols)
    def reverse(i):
        return int(format(i, '0%db' % n)[::-1], 2)
    edges = [0, d.size-1, d.size//2]+[rng.randrange(d.size) for _ in range(17)]
    total, checked = 0, 0
    for i in range(1 << n):
        y = reverse(i)
        end = total+a[y]**2
        for r in edges:
            if total <= r < end:
                assert d.unrank(r) == y
                checked += 1
        total = end
    assert total == d.size and checked == len(edges)


def verifier(physical):
    output = []
    for mode in CASES:
        rows = source(3, mode)
        costs = original_scores(rows, mode, 6) if physical else None
        def verify(y):
            x = tuple(y >> j & 1 for j in range(6))
            return not (costs[x] if physical else bad(rows, x))
        output.append({y for y in range(64) if verify(y)})
    assert output == [{35}, {28, 35}, set()]
    return output


def small(files):
    n, rng = 12, Random(2221)
    a = [rng.getrandbits(999)+2**999 for _ in range(n)]
    h = [rng.getrandbits(2000) for _ in range(n)]
    def planted(x):
        v = [1-2*(x >> j & 1) for j in range(n)]
        return sum(i*j for i, j in zip(a, v))**2+sum(i*j for i, j in zip(h, v))
    full = budget(n, F(1, 2))
    for b in (True, False):
        raw = polar(n, [(1, a)], h, -planted(35), b)
        assert raw.width == 1
        energies = [raw.score(x) for x in range(1 << n)]
        assert energies.count(0) == 1 and energies[35] == 0
        assert all(z == planted(x)-planted(35) for x, z in enumerate(energies))
        ref = [1 if z >= int(not b) else -1 for z in energies]
        goal = law(ref)
        print("ties", b, "true", [str(actual(goal, v)) for v in files])
        for k in (1, 8, 64, 512, 2048, full):
            learner = Quadratic(raw.h, raw.b, raw.c, b)
            d = Diagram(n, learner, independent_panels(n, k, Random(11), k == full))
            got = [d.sign(x) for x in range(1 << n)]
            intervals(d, got, rng)
            dist = law(got)
            err = tv(dist, goal)
            mistakes = sum(x != y for x, y in zip(ref, got))
            assert err**2 <= 4*F(mistakes, 1 << n)
            if k == full:
                assert got == ref
            if k == 64 and b:
                assert (mistakes, err, max(d.widths)) == (79, F(204231, 2097152), 14)
            print(k, max(d.widths), learner.calls, len(learner.cache), mistakes, err,
                  [str(actual(dist, v)) for v in files], flush=True)

def accepted(d, files):
    """First twelve Fourier bits suffice for the decoder. Sum the suffix exactly."""
    hist = Counter()
    def visit(bits, vec, j, weight):
        if not weight:
            return
        if j == 12:
            hist[bits] = F(weight, d.size)
            return
        for b in (0, 1):
            a, w = d.branch(j, vec, b)
            visit(bits | b << j, a, j+1, w)
    visit(0, [1], 0, d.size)
    assert sum(hist.values()) == 1
    return [actual(hist, f) for f in files]


def symmetric_panels(raw, count, rng):
    """Collapse a tested suffix by its weight after checking exchangeability."""
    n = raw.n
    assert len(set(raw.b)) == 1 and len({raw.h[i][j] for i in range(n) for j in range(i)}) == 1
    for j in range(1, n+1):
        if count and (1 << (n-j)) > count:
            weights = {rng.getrandbits(n-j).bit_count() for _ in range(count)}
        else:
            weights = range(n-j+1)
        yield tuple(((1 << w)-1) << j for w in sorted(weights))


def differences(d, sign_by_weight):
    layer = {(0, 0): 1}
    for links in d.layers:
        nxt = Counter()
        for (i, w), v in layer.items():
            for b in (0, 1):
                nxt[links[i][b], w+b] += v
        layer = nxt
    assert sum(layer.values()) == 1 << len(d.layers)
    return sum(v for (i, w), v in layer.items() if d.output[i] != sign_by_weight[w])


def larger(files):
    n, eps, cutoff = 48, F(3, 4), 12
    k = budget(n, eps)
    assert k == 199339
    raw = polar(n, [(1, [1]*n)], [0]*n, -(n-2*cutoff)**2)
    assert raw.width == 1
    sig = [raw((1 << w)-1) for w in range(n+1)]
    ref = Diagram(n, raw, symmetric_panels(raw, 0, None))
    assert differences(ref, sig) == 0
    d = Diagram(n, raw, symmetric_panels(raw, k, Random(821)))
    cnt = differences(d, sig)
    assert cnt == 1420606022
    a, b = accepted(ref, files), accepted(d, files)
    assert all((x-y)**2 <= 4*F(cnt, 1 << n) for x, y in zip(a, b))
    print("48-site", k, "sampled signs", d.tests, "widths", max(ref.widths), max(d.widths),
          "mistakes", cnt, "verified", [str(x) for x in a], [str(x) for x in b],
          "one-third rank", d.unrank(d.size//3), flush=True)


def cut_controls():
    # Rank two off the diagonal and a tridiagonal band with full global rank.
    n = 10
    sq = [(3, list(range(1, n+1))), (-1, [1, -1]*(n//2))]
    raw = polar(n, sq, [i*i-5 for i in range(n)], -80)
    assert raw.width == 2 and rank(raw.h) == n
    band = Quadratic([[int(abs(i-j)==1) for i in range(n)] for j in range(n)],
                     [(-1)**i for i in range(n)], 0)
    assert band.width == 1 and rank(band.h) == n
    order = list(range(0, n, 2))+list(range(1, n, 2))
    permuted = Quadratic([[band.h[i][j] for j in order] for i in order],
                         [band.b[i] for i in order], band.c)
    assert permuted.width == n//2
    for model in (raw, band, permuted):
        d = Diagram(n, model, independent_panels(n, budget(n, 1), Random(7), True))
        signs = [model(i) for i in range(1 << n)]
        assert [d.sign(i) for i in range(1 << n)] == signs
        intervals(d, signs, Random(7))
        print("cut", model.width, "zero-diagonal rank", rank(model.h),
              "states", max(d.widths))


if __name__ == "__main__":
    files = verifier("--physical" in sys.argv)
    small(files)
    larger(files)
    cut_controls()
