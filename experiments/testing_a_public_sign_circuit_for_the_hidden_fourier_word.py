"""Bounded fair-bit generator for a threshold of signed Fourier characters.

The small finite examples use shorter lists than the proved asymptotic
sufficient budget. No circuit fitting or secret indices enter the public scan.
"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import comb, isqrt
from random import Random
import sys

from controlled_sweeps_across_mounted_copy_cycles import CASES, source, bad
from listing_quadratic_images_of_fourier_labels import plant, reference
from quantum_source_fingerprint import fwht
from sampling_a_prefix_through_shared_coherent_memory import original_scores


def ceiling_log(a):
    assert a > 0
    return (a-1).bit_length()


def sufficient(n, r, ell, q):
    theta = F(1, 2*ell*(2*ell**2)**r)
    z = 8+ceiling_log(theta.denominator)
    return max(2048*q**4*(2*n+z), 2*z*theta.denominator)


def parameters(m, count, theta):
    w = ceiling_log(4096*count*(2*m+8)*theta.denominator)
    t = 1 << ceiling_log(1+isqrt(4*w-1))
    b = m+2*w+8
    return w, t, b


def weight(v, b, t):
    """Dyadic approximation at the odd midpoint v/2^(b+1), below 2^b+1."""
    assert v & 1 and abs(v) < t << (b+1) and t >= 2 and t & (t-1) == 0
    a = 2*(t.bit_length()-1)-1
    p = 2*b+2*a+32
    scale = 1 << p
    num, den = v*v, (t*t) << (2*b+2)
    term = total = scale
    for i in range(1, p+1):
        term = term*num//(den*i)
        total += (-1 if i & 1 else 1)*term
        if not term:
            break
    total = min(scale, max(0, total))
    for _ in range(a):
        total = (total*total) >> p
    return total >> (p-b)


class Abort(Exception):
    pass


class Generator:
    def __init__(self, n, target, ell, count, seed):
        self.n, self.target, self.ell = n, target, ell
        self.r = target.bit_count()
        self.count = count
        self.rng = Random(seed)
        self.nodes, self.weights, self.theta = reference(n, self.r, ell)
        self.w, self.t, self.b = parameters(2*n, count, self.theta)
        self.calls = Counter()

    def dyadic(self, k):
        self.calls['bits'] += k
        return self.rng.getrandbits(k)

    def draw(self, n):
        for _ in range(2*self.w):
            z = self.dyadic(ceiling_log(n))
            if z < n:
                return z
        raise Abort

    def flip(self, p):
        assert 0 <= p <= 1
        return self.draw(p.denominator) < p.numerator

    def label(self):
        if self.dyadic(1):
            return self.dyadic(2*self.n)
        for _ in range(4*self.w):
            self.calls['proposals'] += 1
            if self.flip(self.theta/(2+self.theta)):
                y = self.target
                break
            i = self.draw(self.ell)
            q, d = self.nodes[i], self.weights[i]
            y = sum(int(self.flip(q)) << j for j in range(self.n))
            change = self.ell*self.theta*d/q**self.r if self.target & y == self.target else 0
            if self.flip((F(1)-change)/2):
                break
        else:
            raise Abort
        z = 0
        for j in range(self.n):
            code = 3 if y >> j & 1 else self.draw(3)
            z |= ((code & 1) | ((code >> 1) << self.n)) << j
        return z

    def coefficient(self):
        b, t = self.b, self.t
        for _ in range(2*t*self.w):
            self.calls['midpoints'] += 1
            v = 2*(self.dyadic(t.bit_length()+b)-(t << b))+1
            if self.dyadic(b) < weight(v, b, t):
                return v
        raise Abort

    def circuit(self):
        try:
            return [(self.label(), self.coefficient()) for _ in range(self.count)]
        except Abort:
            self.calls["abort"] += 1
            return [(0, 1)]*self.count


def decode(n, z, offset):
    return (z & (z >> n) & ((1 << n)-1)) ^ offset


def public_scan(n, terms, offset, verifier):
    return {decode(n, z, offset) for z, _ in terms if verifier(decode(n, z, offset))}


def spectrum(n, terms, *, positive=True):
    """Full numerical control only, with exact integer Walsh arithmetic."""
    hist = [0]*4**n
    for z, coeff in terms:
        hist[z] += coeff
    v = fwht(hist)
    amp = fwht(1 if (x > 0 or (x == 0 and positive)) else -1 for x in v)
    assert sum(a*a for a in amp) == len(hist)**2
    return v.count(0), amp


def masses(n, terms, offset, positive=True):
    zeros, amp = spectrum(n, terms, positive=positive)
    law = Counter()
    for z, a in enumerate(amp):
        law[decode(n, z, offset)] += F(a*a, 16**n)
    return zeros, law

def verify_weights():
    # Independent decimal checks of the rounded midpoint weights.
    with localcontext() as ctx:
        ctx.prec = 150
        for b, t in ((6, 2), (80, 16), (100, 16)):
            rng = Random(591)
            scale = 1 << b
            indices = range(t*scale) if b == 6 else [rng.randrange(t*scale) for _ in range(500)]
            for i in indices:
                v = 2*i+1
                x = Decimal(v)/(2*scale)
                assert abs(Decimal(weight(v, b, t))-scale*(-x*x/2).exp()) < 2
                assert weight(-v, b, t) == weight(v, b, t)
    for r, ell in ((1, 3), (2, 4)):
        target = (1 << r)-1
        _, expected, theta, _, _ = plant(6, r, ell, target)
        nodes, weights, _ = reference(6, r, ell)
        got = []
        for y in range(64):
            m = y.bit_count()
            accepted = theta*(y == target)
            for q, w in zip(nodes, weights):
                change = ell*theta*w/q**r if target & y == target else 0
                assert 0 <= (F(1)-change)/2 <= 1
                accepted += (F(1)-change)*q**m*(1-q)**(6-m)/ell
            got.append(accepted)
        assert sum(got) == 1
        for z, val in enumerate(expected):
            y = decode(6, z, 0)
            assert F(1, 8192)+got[y]/(2*3**(6-y.bit_count())) == val


def subjects(big):
    # Initial low precision exploration, including opposite choices at zero.
    data = {}
    n, offset = 6, 34
    _, mu, _, _, _ = plant(6, 1, 3, 1)
    for seed in (17, 18, 19, 20):
        rng = Random(seed)
        ids = rng.choices(range(4096), weights=mu, k=64)
        terms = [(z, round(16*rng.gauss(0, 1))) for z in ids]
        zeros, law = masses(n, terms, offset)
        _, alt = masses(n, terms, offset, positive=False)
        if seed == 18:
            assert zeros == 24 and law[35] != alt[35]
        if seed == 19:
            assert len(set(ids)) == 63
        print("coarse", seed, "zero", zeros, "positive/negative ties", law[35], alt[35])
        data["coarse"+str(seed)] = terms, law
    for seed, count in [(a, 64) for a in range(17, 21)]+([(18, sufficient(6, 1, 3, 1))] if big else []):
        gen = Generator(n, 1, 3, count, seed)
        terms = gen.circuit()
        assert not gen.calls['abort']
        zeros, law = masses(n, terms, offset)
        # Compare the full covariance kernel with the planted, pre-rounding law.
        histogram = Counter(i for i, _ in terms)
        empirical = fwht(F(histogram[i], count)-p for i, p in enumerate(mu))
        error = max(map(abs, empirical))
        if count > 64:
            assert error <= F(1, 32) and count == 55296
        if seed == 18 and count == 64:
            assert len(histogram) == 62 and law[35] == F(271587, 4194304)
        hits = sum(decode(n, z, offset) == 35 for z, _ in terms)
        assert hits
        print("dyadic", seed, "count", count, gen.calls, "zero", zeros, "hits", hits,
              "max covariance error", float(error), "masses", law[35], law[28], flush=True)
        data["dyadic"+str(count)+"-"+str(seed)] = terms, law
    # Legal exceptional description. Coalescing gives weights 2,3,3.
    terms = [(1, 1), (1, 1), (64, 3), (2, 3)] + [(0, 1), (0, -1)]*30
    zeros, law = masses(6, terms, offset)
    assert not zeros and law[35] == F(1, 4) and law[34] == F(3, 4)
    assert all(decode(6, z, offset) != 35 for z, _ in terms)
    data["exception"] = terms, law
    return data


def verify(data, physical):
    for mode in CASES:
        rows = source(3, mode)
        actual = original_scores(rows, mode, 6) if physical else None
        def verifier(y):
            word = tuple(y >> j & 1 for j in range(6))
            return not (actual[word] if actual is not None else bad(rows, word))
        for key, (terms, law) in data.items():
            printed = public_scan(6, terms, 34, verifier)
            measured = sum(p for y, p in law.items() if verifier(y))
            if mode == "none":
                assert not printed and measured == 0
            elif key == "exception":
                assert not printed and measured == F(1, 4)
            else:
                assert 35 in printed and measured >= law[35] > 0
        print(mode, "verified", len(data), "descriptions, same labels and coefficients", flush=True)


def size():
    n, r, ell, q = 65536, 3, 18, 8
    count = sufficient(n, r, ell, q)
    theta = F(1, 2*ell*(2*ell**2)**r)
    w, t, b = parameters(2*n, count, theta)
    alpha = (1+2*ell)*theta/(2*3**(ell-r))
    assert q*q*alpha <= F(1, 16) and F(2*(q+16), comb(n, r)) <= theta/32
    print("symbolic", theta, count, w, t, b, "term bits", count*(2*n+b+t.bit_length()+2))


if __name__ == "__main__":
    size()
    verify_weights()
    verify(subjects("--full-budget" in sys.argv), "--physical" in sys.argv)
