"""Reverse sampling under a shared register. Exact small checks with rational gates.

Pass --physical for terminal replay of all candidates on the signed source files
whose digests were checked against the actual 6c3ed0f0 writer by 62715950a.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import product
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, bad, source, words
from moving_a_witness_at_one_mounted_junction import (
    board_literals, clauses_at, encode, lift, loss, parse, ring,
)


def coherent(rows, n):
    def hadamard(state):
        out = Counter()
        for (x, c), z in state.items():
            for d in range(2):
                out[x, d] += (-1)**(c*d)*z
        return out
    edges = {tuple(sorted([a-1, b-1])): h for ((a, _), (b, h)) in rows[:-2:2]}
    state = Counter({((b,)+(0,)*(n-1), 0): 1 for b in range(2)})
    for j in range(n-1):
        midway = hadamard(state)
        for (x, c) in midway:
            midway[x, c] *= (-1)**(c*(x[j] ^ edges[j, j+1]))
        out = Counter()
        for (x, c), z in hadamard(midway).items():
            out[x[:j+1]+(c,)+x[j+2:], x[j+1]] += z
        assert all(v >= 0 for v in out.values())
        state = +out
    assert sum(z*z for z in state.values()) == 2*4**(n-1)
    assert len(state) == 2 and all(not c for _, c in state)
    # One coin, followed by direct propagation on the path.
    for x, c in state:
        assert all(x[j]^x[j+1] == edges[j, j+1] for j in range(n-1))
    return {x: F(z*z, 2*4**(n-1)) for (x, _), z in state.items()}


def fresh(n):
    # At each H-phase-H link measuring the first H leaves two equally
    # likely histories. The second H yields either outgoing bit with prob 1/2.
    dist = {(b,): F(1, 2) for b in range(2)}
    for _ in range(n-1):
        out = Counter()
        for x, w in dist.items():
            for _, b in product(range(2), repeat=2):
                out[x+(b,)] += w/4
        dist = out
    assert all(dist[x] == F(1, 2**n) for x in words(n))
    return dist


def original_scores(rows, mode, n):
    table, values = board_literals(rows, dict.fromkeys(range(1, n+1), 0))
    p, _, _ = ring(table, values)
    tape = encode(clauses_at(p))
    assert sha256(tape).hexdigest() == CASES[mode]
    actual = list(parse(tape))
    assert len(actual) == 12*len(p)
    scores = {}
    for x in words(n):
        tab, vals = board_literals(rows, dict(enumerate(x, 1)))
        perm, t, _ = ring(tab, vals)
        assert perm == p and tab == table
        scores[x] = loss(actual, lift(t))
        assert scores[x] == 3*len(bad(rows, x))
    print(mode, len(actual), "clauses, sum of losses", sum(scores.values()), flush=True)
    return scores


def path_checks(physical):
    for n in (6, 10):
        for mode, solutions in zip(CASES, (1, 2, 0)):
            rows = source(n//2, mode)
            scores = (original_scores(rows, mode, n) if n == 6 and physical
                      else {x: len(bad(rows, x)) for x in words(n)})
            a, b = coherent(rows, n), fresh(n)
            clean, fair = [sum(v for y, v in dist.items() if not scores[y]) for dist in (a, b)]
            assert clean == F(solutions, 2) and fair == F(solutions, 2**n)
            print(n, mode, clean, fair, "clean losses", [scores[x] for x in sorted(a)], flush=True)

def eye(d):
    return tuple(tuple(int(i == j) for j in range(d)) for i in range(d))


def trace(m):
    return sum(r[i] for i, r in enumerate(m))


class Memory:
    """Real small gates. A discarded label copies a context-dependent bit."""
    def __init__(self, n, d, record):
        assert d in (2, 4)
        self.n, self.d, self.record = n, d, record

    @cache
    def gate(self, prefix, tail, bit, memory):
        # Build each orthogonal column by rational plane rotations on
        # the target and the memory, using both kinds of control.
        d = self.d
        flip = (sum(prefix) + (tail[0] if tail else 0) + (len(tail) >= 2 and tail[-2]*tail[-1])) % 2
        u = bit*d + memory
        e = (memory ^ bit ^ (sum(tail) % 2)) & 1 if self.record else 0
        col = [int(i == u) for i in range(2*d)]
        for r in range((2*d).bit_length()-1):
            for a in range(2*d):
                if (a >> r) & 1:
                    continue
                b = a + 2**r
                p, q = (F(3, 5), F(4, 5)) if (r+flip) % 2 else (F(5, 13), F(12, 13))
                q *= (-1)**((a & 1)+flip)
                col[a], col[b] = p*col[a]-q*col[b], q*col[a]+p*col[b]
        return e, tuple(col)

    def initial(self):
        # Tractable, entangled input on all addressed source bits and the memory.
        state = {}
        for x in words(self.n):
            for v in words(self.d.bit_length()-1):
                m = sum(b << i for i, b in enumerate(v)) ^ x[-1]
                a = F((-1)**(v[0]*x[0]*x[-1]))
                for t in x+v:
                    a *= F(3+t, 5)
                state[x, m] = a
        assert sum(a*a for a in state.values()) == 1
        return state

    def literal_forward(self, state):
        # Independent full state with every discarded label retained.
        direct = {(x, m, ()): a for (x, m), a in state.items()}
        for j in range(self.n):
            out = Counter()
            for (x, m, tags), a in direct.items():
                e, col = self.gate(x[:j], x[j+1:], x[j], m)
                for u, r in enumerate(col):
                    y = x[:j]+(u//self.d,)+x[j+1:]
                    out[y, u % self.d, tags+(e,)] += a*r
            direct = out
        result = Counter()
        for (y, _, _), a in direct.items():
            result[y] += a*a
        assert sum(result.values()) == 1
        return result

    def pull(self, z, b, c, xs, ys, effect):
        d = self.d
        r = range(d)
        off = d*z[-1]
        # Both branches must emit the same physical garbage label.
        def entry(i, j):
            e, a = self.gate(z[:-1], xs, b, i)
            f, v = self.gate(z[:-1], ys, c, j)
            if e != f:
                return F(0)
            return sum(a[off+h]*effect[h][l]*v[off+l] for h in r for l in r)
        return tuple(tuple(entry(i, j) for j in r) for i in r)

    def matrix(self, z, x, y):
        p = eye(self.d)
        for j in range(len(z)-1, -1, -1):
            p = self.pull(z[:j+1], x[j], y[j], x[j+1:], y[j+1:], p)
        return p

    def reverse(self, z, tail, rng=None):
        # Exact reverse law, or one path when supplied a tape.
        def go(pre, s, p, w):
            t = trace(p)
            assert t > 0 and w == t/self.d
            if not pre:
                children = [F(p[i][i], t) for i in range(self.d)]
            else:
                deeper = [self.pull(pre, b, b, s, s, p) for b in range(2)]
                children = [F(trace(h), t) for h in deeper]
            assert min(children) >= 0 and sum(children) == 1
            rem = F(1)
            for b, q in enumerate(children):
                if not q:
                    continue
                if rng:
                    hit = q/rem
                    rem -= q
                    if rng.randrange(hit.denominator) >= hit.numerator:
                        continue
                if pre:
                    yield from go(pre[:-1], (b,)+s, deeper[b], w*q)
                else:
                    yield (s, b), w*q
                if rng:
                    return
        yield from go(z, tail, eye(self.d), F(1))

    def check(self):
        init = self.initial()
        direct = self.literal_forward(init)
        rng = Random(4183)
        trials = keys = negative = 0
        for k in range(self.n+1):
            for z in words(k):
                keys += 1
                mass = mean = second = F(0)
                for s in words(self.n-k):
                    p = {u: q*self.d for u, q in self.reverse(z, s)}
                    u, prob = next(self.reverse(z, s, rng))
                    assert prob*self.d == p[u]
                    assert sum(p.values()) == self.d
                    for x, y in product(words(k), repeat=2):
                        m = self.matrix(z, x+s, y+s)
                        for i, j in product(range(self.d), repeat=2):
                            a, b = (x+s, i), (y+s, j)
                            if a == b:
                                assert p.get(a, 0) == m[i][j]
                            q = init[a]**2 * p.get(b, 0)
                            r = init[b]**2 * p.get(a, 0)
                            t = init[a] * m[i][j] * init[b]
                            assert t*t <= q*r
                            score = 2*t/(q+r) if q+r else F(0)
                            assert abs(score) <= 1
                            trials += 1
                            negative += score < 0
                            mass += q/self.d
                            mean += q*score
                            second += q*score**2*self.d
                assert mass == 1
                assert mean == sum(a for y, a in direct.items() if y[:k] == z)
                assert mean**2 <= second <= self.d
        assert negative
        print("n,D,record,prefixes,terms,negative", self.n, self.d, self.record, keys, trials, negative)
        return direct

def trace_controls():
    # First source bit is 0, second is +. First control leaves every
    # fixed-context local channel identical, H on the suffix reads out.
    for which in ("clear", "copy", "phase"):
        result = Counter()
        for x in range(2):
            tag = x if which == "copy" else 0
            for y in range(2):
                result[tag, y] += F((-1)**(x*y+x*(which == "phase")), 2)
        p = sum(a*a for (_, b), a in result.items() if not b)
        assert p == {"clear": 1, "copy": F(1, 2), "phase": 0}[which]
        print(which, "00 prefix", p)
    # Full erasure: measure & reset each source bit to zero. The effect
    # at all-zero is the identity. The scaled score hits only on equality.
    for n in range(1, 9):
        d = 2**n
        scores = Counter(d*int(x == y) for x, y in product(range(d), repeat=2))
        assert scores == {d: d, 0: d*(d-1)}
        assert sum(k*k*v for k, v in scores.items()) == d**3
    print("discard-then-reset second moment", d)


def swap_loss(k):
    # Swap k old bits into k coherent memory sites, each initially zero.
    # Enumerate the actual inverse actions from the observed all-zero output.
    # Reverse sampling chooses a uniform final memory string u.
    d = 2**k
    trials = Counter()
    for u in range(d):
        y, work = 0, u
        for j in reversed(range(k)):
            change = (y ^ work) & (1 << j)
            y ^= change
            work ^= change
        assert work == 0 and y == u
        for x in range(d):
            # The final hidden states for x and u give orthogonality exactly.
            trials[d * int(y == x)] += 1
    assert sum(v*w for v, w in trials.items()) == d**2
    assert sum(v*v*w for v, w in trials.items()) == d**3
    return d

if __name__ == "__main__":
    for n, d in [(3, 2), (2, 4)]:
        assert Memory(n, d, False).check() != Memory(n, d, True).check()
    trace_controls()
    print("unitary swap second moments", [swap_loss(k) for k in range(1, 9)])
    path_checks("--physical" in sys.argv)
