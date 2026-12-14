"""Constrained Fourier measurement of one public weighted sign rule.

All transitions, amplitudes, sampler intervals and error certificates are
integer or rational. Direct truth tables are only for the finite checks.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, source, bad
from quantum_source_fingerprint import fwht
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def reduce_row(row, basis, tag=0):
    while row:
        pivot = row.bit_length()-1
        if pivot not in basis:
            break
        r, v = basis[pivot]
        row, tag = row ^ r, tag ^ v
    return row, tag


def checks(cols):
    """On the slot bits of attainable character evaluations."""
    basis, rels = {}, []
    for j, c in enumerate(cols):
        row, dep = reduce_row(c, basis, 1 << j)
        if row:
            basis[row.bit_length()-1] = row, dep
        else:
            rels.append(dep)
    return len(basis), [sum(((r >> j) & 1) << k for k, r in enumerate(rels))
                        for j in range(len(cols))]


def projection(cols, bits):
    y = 0
    for j, x in enumerate(cols):
        if bits >> j & 1:
            y ^= x
    return y


def compressed(counts, tol):
    """Round each conditional support down, never joining heavy atoms."""
    if not tol:
        return {s: s for s in counts}
    limit = int(sum(counts.values())*tol)
    image, used = {}, 0
    for s, mass in sorted(counts.items()):
        if not used or used+mass > limit:
            first, used = s, 0
        image[s] = first
        used += mass
    return image


class Threshold:
    def __init__(self, cols, weights, bias=0, *, positive=True, epsilon=0):
        assert len(cols) == len(weights) and all(c >= 0 for c in cols)
        assert all(isinstance(c, int) for c in [*cols, *weights, bias])
        assert 0 <= epsilon <= 1
        self.cols = tuple(cols)
        self.rank, h = checks(self.cols)
        self.size = 1 << (len(cols)+self.rank)
        self.delta = F(epsilon)**2/(4*max(1, len(cols)))
        suffix = [None]*len(h)
        basis = {}
        for j in reversed(range(len(h))):
            suffix[j] = basis.copy()
            row, _ = reduce_row(h[j], basis)
            if row:
                basis[row.bit_length()-1] = row, 0
        states = {(0, bias): 1}
        self.layers = []
        self.widths = []
        self.merged = 0
        for j, (test, weight) in enumerate(zip(h, weights)):
            counts = defaultdict(Counter)
            pairs = []
            for (s, val), mass in states.items():
                pair = []
                for bit in (0, 1):
                    nxt = s ^ (test if bit else 0)
                    if reduce_row(nxt, suffix[j])[0]:
                        pair.append(None)
                    else:
                        t = val + (-weight if bit else weight)
                        counts[nxt][t] += mass
                        pair.append((nxt, t))
                pairs.append(pair)
            maps = {s: compressed(v, self.delta) for s, v in counts.items()}
            states = Counter()
            for s, data in counts.items():
                for val, mass in data.items():
                    states[s, maps[s][val]] += mass
            ids = {state: z for z, state in enumerate(states)}
            self.layers.append([tuple(-1 if v is None else ids[v[0], maps[v[0]][v[1]]]
                                      for v in pair) for pair in pairs])
            self.widths.append((len(counts), len(states)))
            self.merged += sum(map(len, counts.values())) - len(states)
        assert sum(states.values()) == 1 << self.rank and all(s == 0 for s, _ in states)
        self.output = [1 if v > 0 or (positive and v == 0) else -1 for s, v in states]
        self.gram = [None]*(len(h)+1)
        self.gram[-1] = [[x*y for y in self.output] for x in self.output]
        for j in reversed(range(len(h))):
            layer, g = self.layers[j], self.gram[j+1]
            self.gram[j] = [[(g[a][c] if a >= 0 and c >= 0 else 0)
                             + (g[b][d] if b >= 0 and d >= 0 else 0)
                             for c, d in layer] for a, b in layer]
        assert self.gram[0] == [[1 << self.rank]]

    def sign(self, x):
        state = 0
        for c, layer in zip(self.cols, self.layers):
            state = layer[state][(x & c).bit_count() & 1]
            assert state >= 0
        return self.output[state]

    def branch(self, j, vector, bit):
        g = self.gram[j+1]
        nxt = [0]*len(g)
        for v, (a, b) in zip(vector, self.layers[j]):
            if a >= 0:
                nxt[a] += v
            if b >= 0:
                nxt[b] += -v if bit else v
        nn = [(i, v) for i, v in enumerate(nxt) if v]
        val = sum(v*w*g[i][k] for i, v in nn for k, w in nn)
        assert val >= 0
        return nxt, val << (len(self.cols)-j-1)

    def unrank(self, rank):
        """One fixed draw takes rank+number_of_terms independent fair bits."""
        assert 0 <= rank < self.size
        vector, weight, result = [1], self.size, 0
        for j, c in enumerate(self.cols):
            new, left = self.branch(j, vector, 0)
            if rank < left:
                vector, weight = new, left
            else:
                rank -= left
                vector, right = self.branch(j, vector, 1)
                assert right+left == weight
                weight = right
                result ^= c
        assert 0 <= rank < weight
        return result

    def enumerate(self):
        # Finite control only. Charge every completed interval at both ends.
        dist = Counter()
        def rec(j, vector, base, mass, label):
            if j == len(self.cols):
                assert self.unrank(base) == self.unrank(base+mass-1) == label
                dist[label] += mass
                return
            for b in (0, 1):
                v, value = self.branch(j, vector, b)
                if value:
                    rec(j+1, v, base, value, label ^ (self.cols[j] if b else 0))
                    base += value
                    mass -= value
            assert mass == 0
        rec(0, [1], 0, self.size, 0)
        return Counter({i: F(w, self.size) for i, w in dist.items()})


def truth(cols, weights, bias=0, positive=True):
    return [1 if sum(w*(-1)**((c & x).bit_count() % 2)
                     for c, w in zip(cols, weights))+bias >= int(not positive)
            else -1 for x in range(1 << max(cols, default=0).bit_length())]


def law(signs):
    return Counter({i: F(a*a, len(signs)**2) for i, a in enumerate(fwht(signs)) if a})


def tv(x, y):
    return sum(abs(x[i]-y[i]) for i in x.keys() | y.keys())/2


def actual(dist, accepted):
    return sum(p for z, p in dist.items() if (34 ^ (z & (z >> 6) & 63)) in accepted)


def compare(physical=False):
    valid = []
    for mode in CASES:
        rows = source(3, mode)
        costs = original_scores(rows, mode, 6) if physical else None
        def verified(y):
            bits = tuple(y >> j & 1 for j in range(6))
            return not (costs[bits] if physical else bad(rows, bits))
        valid.append({y for y in range(64) if verified(y)})
    assert valid == [{35}, {28, 35}, set()]
    for cols in ([1, 2, 4, 8], [1, 1, 64, 2], [1, 64, 2, 67]):
        for weights in ([1, 1, 3, 3], [1, -1, 3, 3]):
            for positive in (True, False):
                t = Threshold(cols, weights, positive=positive)
                dist = t.enumerate()
                assert dist == law(truth(cols, weights, positive=positive))
                incoherent = Counter()
                slots = law(truth([1, 2, 4, 8], weights, positive=positive))
                for z, p in slots.items():
                    incoherent[projection(cols, z)] += p
                verified = [actual(dist, u) for u in valid]
                assert verified[0] == verified[1] and verified[2] == 0
                if cols[:2] == [1, 1]:
                    assert verified[0] == (F(1, 4) if weights[1] == 1 else 0)
                    assert actual(incoherent, valid[0]) == F(1, 8)
                if cols == [1, 64, 2, 67] and weights[1] == 1:
                    assert verified[0] == F(1, 2)
                assert tv(dist, incoherent) == (F(1, 4) if t.rank == 3 else 0)
                print(cols, weights[1], int(positive), "verified", *verified,
                      "independent", actual(incoherent, valid[0]), "TV", tv(dist, incoherent))
    return valid

def big_coefficients(valid):
    # A nontrivial relation, hence two aliases per raw Fourier output.
    d = 12
    cols = [1 << i for i in range(d)]+[(1 << d)-1]
    rng = Random(374)
    weights = [rng.getrandbits(999)+2**999 for _ in cols]
    bias = -sum(w*(-1)**((c & 35).bit_count() % 2) for c, w in zip(cols, weights))
    target = truth(cols, weights, bias)
    assert target[35] == 1 and truth(cols, weights, bias, False)[35] == -1
    for eps in (F(1, 2), F(3, 4)):
        t = Threshold(cols, weights, bias, epsilon=eps)
        h = [t.sign(i) for i in range(1 << d)]
        count = sum(x != y for x, y in zip(target, h))
        assert all(x >= y for x, y in zip(target, h))
        err = tv(law(target), law(h))
        assert 0 < err**2 <= 4*F(count, len(h)) <= eps**2
        assert (count, err) == ((18, F(2639, 65536)) if eps == F(1, 2)
                                else (34, F(8105, 131072)))
        # Independent cumulative sums of the raw amplitudes, with each
        # preimage given its exact unnormalized count.
        a = fwht(h)
        checks = [0, t.size-1]+[rng.randrange(t.size) for _ in range(10)]
        z, index = sorted(checks), 0
        cumulative = 0
        for i in range(1 << len(cols)):
            slot = int(format(i, '0%db' % len(cols))[::-1], 2)
            raw = projection(cols, slot)
            cumulative += a[raw]**2
            while index < len(z) and z[index] < cumulative:
                assert t.unrank(z[index]) == raw
                index += 1
        assert index == len(z) and cumulative == t.size
        print("1000 bit", eps, "largest layer", max(t.widths), "merges", t.merged,
              "mistakes", count, "TV", err, "measured",
              [(str(actual(law(target), v)), str(actual(law(h), v))) for v in valid],
              flush=True)


def further():
    rng = Random(71)
    total = 0
    for n in range(9):
        for _ in range(15):
            cols = [rng.randrange(32) for j in range(n)]
            weights = [rng.randrange(-5, 6) for j in range(n)]
            bias = rng.randrange(-3, 4)
            for positive in (False, True):
                t = Threshold(cols, weights, bias, positive=positive)
                assert t.enumerate() == law(truth(cols, weights, bias, positive))
                total += 1
    print("all endpoints", total)
    for rep in (20, 40):
        cols = [z << 3*j for j in range(rep) for z in (1, 2, 4, 7)]
        t = Threshold(cols, [1, 1, 3, 3]*rep)
        assert t.rank == 3*rep and max(t.widths) == (2, 8*rep-2)
        print("short cuts", rep, "rank", t.rank, "largest layer", max(t.widths),
              "output at one-third", t.unrank(t.size//3), flush=True)


if __name__ == "__main__":
    big_coefficients(compare("--physical" in sys.argv))
    further()
