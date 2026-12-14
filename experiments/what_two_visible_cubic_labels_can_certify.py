"""Observer receives a public vector-valued quadratic and fresh attempts.
The chart, directions and hidden support are used only by the test generator.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, log2, prod
from random import Random

import numpy as np
from sympy import Poly, symbols

from sidon_interfaces import multiply, rank


def linear(image, x):
    out = 0
    while x:
        t = x & -x
        out ^= image[t.bit_length()-1]
        x ^= t
    return out


class Observer:
    """Recover only the needed relation using public basis and pair evaluations."""
    def __init__(self, d, evaluate):
        self.d = d
        self.polar = [[0]*(2*d) for _ in range(2*d)]
        base = evaluate(0)
        unit = [evaluate(1 << i) for i in range(2*d)]
        for i, j in combinations(range(2*d), 2):
            v = evaluate((1 << i) ^ (1 << j)) ^ unit[i] ^ unit[j] ^ base
            self.polar[i][j] = self.polar[j][i] = v

    def near(self, x, y):
        return rank(linear(row, x ^ y) for row in self.polar) < self.d

    def test(self, attempts, goal):
        words = []
        tried = accepted = 0
        for word in attempts:
            tried += 1
            if word is not None:
                accepted += 1
                if len(words) < goal:
                    words.append(word[0])
        count = sum(self.near(x, y) for x, y in combinations(words, 2))
        return tried, accepted, count, len(words) == goal and count == 0


class Source:
    def __init__(self, d, small_bit, rng):
        self.d, self.q = d, 1 << d
        x = symbols('x')
        assert Poly(x**d+x**small_bit+1, x, modulus=2).is_irreducible
        self.polynomial = self.q ^ (1 << small_bit) ^ 1
        self.offset = rng.randrange(self.q**2)
        self.shift = rng.randrange(self.q)
        self.lin = [rng.randrange(self.q) for _ in range(2*d)]
        self.scramble = [rng.sample(range(2*d), 2) for _ in range(16*d)]
        outer = [1 << i for i in range(d)]
        for _ in range(8*d):
            i, j = rng.sample(range(d), 2)
            outer[i] ^= outer[j]
        self.outer = outer
        assert rank(outer) == d

    def mix(self, x, inverse=False):
        for i, j in reversed(self.scramble) if inverse else self.scramble:
            x ^= ((x >> j) & 1) << i
        return x

    def coordinates(self, x):
        u = self.mix(x) ^ self.offset
        return u % self.q, u // self.q

    def evaluate(self, x):
        a, h = self.coordinates(x)
        mult = lambda u, v: multiply(u, v, self.d, self.polynomial)
        return (linear(self.outer, mult(a ^ h, mult(a, h))) ^
                linear(self.lin, x) ^ self.shift)

    def attempts(self, rows, tries, seed):
        rng = Random(seed)
        for _ in range(tries):
            if rng.randrange((2*self.d)**2):
                yield None
            else:
                a, h = rng.randrange(self.q), rng.choice(rows)
                x = self.mix((h*self.q + a) ^ self.offset, True)
                assert self.coordinates(x) == (a, h)
                yield x, self.evaluate(x)


def rank_checks():
    for d, c in [(3, 1), (5, 2), (21, 2)]:
        rng = Random(d)
        public = Source(d, c, rng)
        reader = Observer(d, public.evaluate)
        differences = (range(1 << (2*d)) if d <= 5 else
                       [rng.randrange(public.q**2) for _ in range(500)])
        hits = []
        for z in differences:
            u = public.mix(z)
            a, h = u % public.q, u // public.q
            hits.append(reader.near(z, 0))
            assert hits[-1] == (0 in (a, h, a ^ h))
        print('directions', d, len(hits), sum(hits))
        if d == 21:
            n, k, q = 64, 256, 1 << d
            trials = 2*n*(2*d)**2
            few = rng.sample(range(q), k)
            for rows in (few, range(q)):
                result = reader.test(public.attempts(rows, trials, 885), n)
                assert result[3] == (len(rows) == q)
                print('lines', len(rows), 'attempts, successes, close, spread', result)
            # Marginals uniform on q, k, q. Remove double counts at equality.
            actual = Fraction(2, q) + Fraction(1, k) - Fraction(2, q*k)
            full = Fraction(3, q) - Fraction(2, q*q)
            no_block_repeat = prod(Fraction(k-j, k) for j in range(n))
            print('near', float(actual), float(full),
                  'false spread at most', float(no_block_repeat),
                  'collision on full at most', float(comb(n, 2)*full))


def resource_separation():
    d = 511
    b, m = 2*d, 3*d
    n = b**20
    attempts = 2*n*b**2
    eps_inv = 4*m*b**2  # p0/m, p0 = n/(2T)
    fee = (8*6912*64 * eps_inv**8 * (m-1 + m*(m+1)//2)).bit_length()
    surprise = (n*n//1728).bit_length()-1
    assert 3*(surprise-fee) > 2*(1+(1+10)**2)
    assert 3*comb(n, 2) * (1 << 110) < 1 << d
    print('analytic calibration', d, 'bits of attempts', attempts.bit_length(),
          'fee', fee, 'surprisal at least', surprise, 'tail/p >', 100)


def small_hidden_support():
    # Exact TV from likelihood ratio on the number of distinct points
    # in retained iid samples. Condition on the attained binomial count.
    q, k, p = 64, 8, Fraction(1, 36)

    def history(n, size):
        law = [Fraction(1)]
        for i in range(n):
            step = [Fraction(0)]*(len(law)+1)
            for r, mass in enumerate(law):
                repeat = mass * r / size
                step[r] += repeat
                step[r+1] += mass-repeat
            law = step
        return law

    for trials in (12, 24, 36, 72):
        tv, loss = Fraction(0), Fraction(0)
        for n in range(trials+1):
            weight = comb(trials, n)*p**n*(1-p)**(trials-n)
            a, b = history(n, q), history(n, k)
            tv += weight*sum(abs(x-y) for x, y in zip(a, b))/2
            loss += weight*(1-b[-1])
        cap = comb(trials, 2)*p*p/k
        assert tv <= loss <= cap
        print('TV', trials, *(f'{float(x):.8f}' for x in (tv, loss, cap)))

    # Both source choices are legitimate graph states, with the same
    # single false word and the same prefilter acceptance.
    public = Source(3, 1, Random(87))
    for size in (k, q):
        state = np.zeros((8, q))
        support = Random(62).sample(range(q), size)
        for x in support:
            state[public.evaluate(x), x] = (float(p)/size)**.5
        state[public.evaluate(0) ^ 1, 0] = float(1-p)**.5
        assert abs(sum(state[public.evaluate(x), x]**2 for x in range(q))-float(p)) < 1e-14
        tails = []
        for j in range(1, 9):
            vals = np.linalg.svd(state.reshape((-1, 1 << j)), compute_uv=False)
            tails.append(sum(vals[k+1:]**2))
        assert size != k or sum(tails) < 1e-25
        print('point support', size, 'sum tail R=9', round(sum(tails), 9))


def fractional_records():
    # A label lies on three lines. Give each compatible line weight 1/3.
    # On a fixed packet we may restrict to only lines touching its support.
    rng = Random(61)
    for d in (2, 3, 4):
        q = 1 << d
        x = np.arange(q**2)
        a, h = x % q, x // q
        slopes = np.stack([a, h, a ^ h])
        joint = np.array([[rng.randrange(1, 20) if rng.random() < .48 else 0
                           for _ in x] for _ in range(20)], dtype=float)
        joint /= joint.sum()
        mu = joint.sum(0)
        assert min(mu) > 0
        w = np.array([mu[(slopes == slopes[:, [j]]).any(axis=0)].sum() for j in x])
        charge = 0
        for row in joint:
            present = row > 0
            if not any(present):
                continue
            L = sum(len(set(u[present])) for u in slopes)/3
            assert sum(mu[present]/w[present]) <= L+1e-12
            nu = row[present]/row.sum()
            price = log2(L)+sum(nu*np.log2(nu/mu[present]))
            assert -sum(nu*np.log2(w[present])) <= price+1e-12
            charge += row.sum()*price
        surprise = -sum(mu*np.log2(w))
        assert -log2(mu @ w) <= surprise+1e-12 and surprise <= charge+1e-12
        print('collision bits, mean and charge', d, round(-log2(mu @ w), 7),
              round(surprise, 7), round(charge, 7))


if __name__ == '__main__':
    rank_checks()
    fractional_records()
    small_hidden_support()
    resource_separation()
