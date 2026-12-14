"""Weighted histories under a measured sign and repeated re-preparation.

The direct reference uses measured amplitudes, independent of the rounded
projection. The one-history path never enumerates strings of prior outcomes.
"""
from fractions import Fraction as F
from random import Random
import sys

from compressing_many_dense_sign_phases_under_a_true_state_tail_bound import (
    State, sweep, scale, rounded, flip, isolated, verifier, add, neg, fwht,
)


def conditional(n, x, k):
    weights = {(0, 0): n*n}
    h = 1
    amp = [1, (-1)**(h*x)]
    out = [(amp[0]+amp[1])//2, (amp[0]-amp[1])//2]
    weights.update({(1, y): (k*t)**2 for y, t in enumerate(out)})
    return {z: F(w, n*n+k*k) for z, w in weights.items()}


def early():
    for n in [4, 4096]:
        p, q = conditional(n, 1, 1), conditional(n, 0, 2)
        tv = sum(abs(p[z]-q[z]) for z in p)/2
        assert tv == q[1, 0] and p[1, 1] and p[1, 0] == q[1, 1] == 0
        print("rare conditional", n, tv)


def fresh(n, off):
    # One flag and two equal two-bit strings in the rare branch.
    terms = [(2*off, 2*n)]+[(1+2*j+8*j, 1) for j in range(4)]
    pairs = []
    for i in range(5):
        def core(b):
            r = [int(z >> i & 1 == b) for z, _ in terms]
            if i == 0:
                return [[x*t[1] for x, t in zip(r, terms)]]
            if i == 4:
                return [[x] for x in r]
            return [[v*int(j == k) for k in range(5)] for j, v in enumerate(r)]
        pairs.append((core(0), core(1)))
    s = State(pairs)
    assert s.norm == 4*(n*n+1)
    return s


def observe(s, h):
    # Measure the low flag bit and re-prepare it as zero.
    c = s.pairs[0][h]
    t = State([(c, [[0]*len(c[0])])]+s.pairs[1:])
    return t, F(t.norm, s.norm)


def project(s, tau):
    # A downward-rounded scalar for the normalized input. Extra precision
    # on the final core isolates effects of the subspace selection.
    tiny = F(1, 2**54)
    b = rounded([F(1)], s.norm, (1 << 60)*max(1, s.norm.numerator))[0]
    y = scale(s, b)
    assert (1-tiny)**2 <= y.norm <= 1
    stats = dict(power=0, lost=0, discarded=0, bond=0)
    y = scale(sweep(y, tau, tiny, stats), 1/(1+tiny))
    assert 0 < y.norm <= 1
    return y


def final(s, h):
    # Hadamards on four data wires after a flag-controlled phase.
    if h:
        s = s.phase(flip(isolated(5, 0)))
    z = State(s.pairs[:1]+[(add(a, b), add(a, neg(b))) for a, b in s.pairs[1:]])
    assert z.norm == 16*s.norm
    return z


def decode(h, data):
    d = (data >> 1 & 3) ^ (data >> 3 & 3)
    return 34 ^ (h*(d & 1)) ^ (62*h*(d >> 1))


def exact(n, off):
    p = F(1, n*n+1)
    out = {}
    for h in (0, 1):
        raw = [int(i == off) if not h else (1 if (i&3) == i >> 2 else 0)
               for i in range(16)]
        if h:
            raw[0] *= -1
        z = fwht(raw)
        if h:
            assert {abs(x) for x in z} == {2}
        for i, a in enumerate(z):
            out[h, i*2] = (p if h else 1-p)*F(a*a, sum(x*x for x in z))
    assert sum(out.values()) == 1
    return out


class Trial:
    def __init__(self, n, tau, off):
        self.start = project(fresh(n, off), tau)
        self.laws = {}
        self.rows = {}
        for h in (0, 1):
            if not any(self.start.amplitude(h+2*j) for j in range(16)):
                continue
            post, ph = observe(self.start, h)
            child = project(post, tau)
            self.rows[h] = ph, child, final(child, h)
            for y, py in self.rows[h][-1].distribution(0, [[1]]).items():
                assert not y & 1
                self.laws[h, y] = self.start.norm*ph*child.norm*py
        self.alive = sum(self.laws.values())
        assert 0 < self.alive <= 1

    def path(self, rounds, rng):
        # One bounded trajectory. Survive the preparatory measurement and
        # then alternate the controlled measurement and a reset.
        half = lambda: F(2*rng.getrandbits(96)+1, 2**97)
        sample = []
        if half() >= self.start.norm:
            return None
        for _ in range(rounds):
            h = self.start.quantile(0, [[1]], half()) & 1
            _, child, z = self.rows[h]
            if half() >= child.norm:
                return None
            y = z.quantile(0, [[1]], half())
            if half() >= self.start.norm:
                return None
            sample.append((h, y))
        return tuple(sample)

    def successes(self, rounds, accepted):
        p = sum((w for (h, y), w in self.laws.items() if decode(h, y) in accepted), F(0))
        return self.start.norm*(self.alive**rounds-(self.alive-p)**rounds)


def compare(n, tau, files, off=0, rounds=16):
    ref = exact(n, off)
    p = F(1, n*n+1)
    z = Trial(n, tau, off)
    tv = (1-z.alive+sum(abs(v-z.laws.get(k, 0)) for k, v in ref.items()))/2
    estimates = [z.successes(rounds, ok) for ok in files]
    actual = [1-(1-p*len(ok)/4)**rounds for ok in files]
    assert all(sum(v for (h, y), v in ref.items() if decode(h, y) in ok) == p*len(ok)/4
               for ok in files)
    assert all(abs(a-b) <= rounds*tv+(1-z.start.norm) for a,b in zip(estimates, actual))
    rng = Random(784)
    trials = [z.path(rounds, rng) for _ in range(8)]
    assert all(t and all(k in z.laws for k in t) for t in trials)
    if n == 2**18 and tau == F(1, 2**16):
        if off:
            assert 1 not in z.rows and estimates == [0]*3 and tv >= p
        else:
            assert 1 in z.rows and all(abs(a-4*b) <= a/10**6 for a,b in zip(actual, estimates))
    else:
        assert 1 in z.rows and all(abs(a-b) <= a/100 for a,b in zip(actual, estimates))
    print(n, "offset", off, "threshold", tau, "bond", z.start.bond,
          "routes", {h: float(row[0]) for h,row in z.rows.items()},
          "TV one", float(tv), "abort", float(1-z.start.norm*z.alive**rounds),
          "truth", list(map(float, actual)), "approx", list(map(float, estimates)), flush=True)


if __name__ == "__main__":
    early()
    files = verifier("--physical" in sys.argv)
    compare(4, F(1, 2**16), files)
    compare(2**18, F(1, 2**16), files)
    compare(2**18, F(1, 2**26), files)
    compare(2**18, F(1, 2**16), files, off=1)
    compare(2**18, F(1, 2**26), files, off=1)
