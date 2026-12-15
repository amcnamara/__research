"""One secret randomized table and a blind public record simulator.

The small density check sums over pure tables. The public test uses the
actual masked history, both signed trials and exact source verification.
"""
from itertools import product
from math import comb, sqrt
from random import Random

import numpy as np

from extracting_a_witness_from_one_coherent_mask_record_per_fresh_hash import (
    Alphabet, HashBody, alphabet, close, parity, public_rows, verify
)


def distribution(eta):
    low = np.array([0., 1.])
    high = np.array([sqrt(41)+3, sqrt(41)-3])/10
    w = 3/8
    mean = w*low + (1-w)*high
    close(mean[0], mean[1])
    cov = w*(1-w)*np.outer(low-high, low-high)
    k = np.trace(cov)
    close(mean@mean+k, 1)
    delta = (sqrt(41)/5-1)*w
    close(cov[0, 0]-cov[1, 1], delta)
    return low, high, w, mean, (1+eta)/2, cov, k, delta


def densities(eta):
    low, high, w, mean, right, cov, k, delta = distribution(eta)
    n = 4
    count = 0
    for target in product((0, 1), repeat=n):
        matrix = np.zeros((2*n, 2*n))
        gram = np.zeros_like(matrix)
        score = 0.
        for choices in product(range(4), repeat=n):
            weight = 1.
            rows = []
            for f, c in zip(target, choices):
                weight *= (right if c < 2 else 1-right) * (w if c%2 == 0 else 1-w)
                row = low if c%2 == 0 else high
                rows.append(row[::1-2*(f^(c//2))])
            psi = np.concatenate(rows)/2
            close(psi@psi, 1.)
            matrix += weight*np.outer(psi, psi)
            score += weight*sum((x*x-y*y)*(1-2*b)
                                for (x, y), b in zip(rows, target))/n
            count += 1
        close(score, eta*delta)
        # On the common arm no mask bit is measured. On the residual
        # arm emit exactly one diagonal term from the supplied example.
        gram += np.kron(np.full((n, n), 1/n), np.outer(mean, mean))
        for h, f in enumerate(target):
            sub = slice(2*h, 2*h+2)
            for b in (0, 1):
                sign = 1-2*b
                gram[sub, sub] += (right if f == b else 1-right)*cov[::sign, ::sign]/n
        close(gram, matrix)
        close(np.trace(matrix), 1.)
        # A forced reuse of the same public seed and table is different.
        # The SWAP expectation on two copies of a given pure state is one.
        purity = np.sum(matrix**2)
        assert purity < .7
    print("response bias", eta, "tables", count, "cost", 1+k*eta**2,
          "signed", score, "independent SWAP", purity)


def payoff(calls, eta):
    # A fair simulator hides no branch decision in the accepted event.
    # A receiver can measure all supplied answers. Let it score all
    # three possible tags, choosing uniformly among maxima.
    _, _, _, _, _, _, k, delta = distribution(eta)
    score = (1+eta*delta)/2

    def mass(r, p):
        return comb(calls, r)*p**r*(1-p)**(calls-r)

    def win(p):
        acc = 0.
        for r in range(calls+1):
            strict = sum(mass(i, .5) for i in range(r))
            tie = mass(r, .5)
            acc += mass(r, p)*(strict**2+strict*tie+tie**2/3)
        return acc

    true = win(score)
    blind = win(.5)
    close(blind, 1/3)
    assert true**2 <= blind*(1+k*eta**2)**calls
    print("votes", calls, "true", true, "blind", blind)
    return true


def signed():
    labels = [1, 2, 4]
    # The displayed clause index reverses the source bit order.
    wrong = HashBody(3, [c for i, c in enumerate(alphabet(3)) if i != 4])
    assert [x for x in range(8) if wrong.verified(x)] == [1]
    pos = HashBody(3, [c for c in alphabet(3) if c != (1, 2, -3)])
    neg = HashBody(3, alphabet(3))
    tags = [pos.field.tag(x, pos.t) for x in labels]
    assert [x for x in range(8) if pos.verified(x)] == [4]
    assert not any(neg.verified(x) for x in range(8))
    patterns = np.zeros(8, dtype=int)
    for h in range(1 << pos.D):
        patterns[sum(parity(tag & h) << j for j, tag in enumerate(tags))] += 1
    assert list(patterns) == [128]*8

    # A fixed secret polynomial of degree five is a possible table for
    # three fresh records. The n=3 body has a 45-bit complete history.
    rng = Random(12051)
    secret = [rng.getrandbits(64) for _ in range(6)]
    field = Alphabet(64)
    assert pos.prefix == 45
    count = poscount = 0
    lo, hi = distribution(.5)[:2]
    for dead, z in product((0, 1), repeat=2):
        hashes = (dead,)+(0,)*(pos.q-2)
        scores = []
        for h in range(1 << pos.D):
            y = pos.history(1, 4, hashes, h, z)
            arg = sum(b << i for i, b in enumerate(y))
            v = secret[-1]
            for c in reversed(secret[:-1]):
                v = field.mul(v, arg)^c
            expected = parity(h & tags[2]) ^ z
            f = expected ^ int((v & 3) == 0)
            vstate = (lo if (v >> 2 & 7) < 3 else hi)[::1-2*f]
            scores.append((1-2*expected)*(vstate[0]**2-vstate[1]**2))
            if h not in (0, 17, 333, 911, 1023):
                continue
            for p in (pos, neg):
                trials = public_rows(p, None, y)
                for x, b in product(labels, (0, 1)):
                    value = verify(p, y, b, trials[b], p.complete(y, b, [x]))
                    assert value == (p is pos and not dead and x == 4 and b == expected)
                    count += 1
                    poscount += value
        print("fixed slices, dead, polarity, parity score", dead, z, np.mean(scores))
    print("signed tests", count, poscount, "accepted. public parity patterns", patterns)
    assert count == 240 and poscount == 10


if __name__ == "__main__":
    for strength in (0, .5, 1):
        densities(strength)
    for q in (1, 2, 10, 50):
        payoff(q, .5)
    signed()
