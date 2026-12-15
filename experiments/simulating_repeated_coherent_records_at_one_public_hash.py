"""A repeated pure mask table, its public simulator, and the cost of fresh seeds.

Small moment matrices only.  The construction in the companion note uses
reversible placement and address checks without enumerating a table.
"""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod, sqrt
from random import Random

import numpy as np

from simulating_clean_mask_records_from_independent_public_replies import (
    HashBody, alphabet, close, distribution, parity, public_rows, verify
)


def true_moment(target, eta, t, shared=False):
    """Draw the whole pure table once. Project after forming the tensor power."""
    n = len(target)
    lo, hi, w, mu, right, cov, kappa, gamma = distribution(eta)
    pairs = np.array(list(product(range(2*n), repeat=t)))
    keep = np.array([len(set(q//2)) == t for q in pairs])
    amp, weights = [], []
    # shared=True uses just one orientation flip for all addresses.
    for orientation in product(range(2), repeat=1 if shared else n):
        prior = prod(right if b == 0 else 1-right for b in orientation)
        for choices in product(range(2), repeat=n):
            weights.append(prior * prod(w if c == 0 else 1-w for c in choices))
            vec = np.concatenate([
                (lo if c == 0 else hi)[::1-2*(f ^ b)]
                for c, f, b in zip(choices, target, orientation*n)]) / sqrt(n)
            amp.append(np.prod(vec[pairs if t == 2 else pairs[keep]], axis=1))
    amp = np.array(amp)
    close(sum(weights), 1)
    gram = (amp.T*weights) @ amp
    if t == 2:
        close(np.trace(gram), 1)
        swap = np.arange(len(pairs)).reshape(2*n, 2*n).T.ravel()
        close(np.trace(gram[:, swap]), 1)
        signs = (1-2*(np.array(target)[pairs//2] ^ (pairs & 1))).prod(axis=1)
        score = signs @ np.diag(gram)
        gram = gram[np.ix_(keep, keep)]
    else:
        score = None
    return gram, len(weights), score


def simulated(target, eta, t):
    """Collect all address tuples with distinct masks. Ordered injection is
    coherent. The labels and the residual subset are classical choices.
    """
    n = len(target)
    lo, hi, w, mu, right, cov, kappa, gamma = distribution(eta)
    diff = (lo-hi)/np.linalg.norm(lo-hi)
    common = mu/np.linalg.norm(mu)
    close(kappa*np.outer(diff, diff), cov)
    indices = [tuple(q) for q in product(range(2*n), repeat=t)
               if len({x//2 for x in q}) == t]
    at = {q: i for i, q in enumerate(indices)}
    gram = np.zeros((len(at), len(at)))
    wrong = np.zeros_like(gram)
    for k in range(t+1):
        # Unordered residual set. Its k! orders give the same density.
        branch = (comb(t, k) * kappa**k * (1-kappa)**(t-k) *
                  factorial(k) / n**k)
        expected = perm(n-k, t-k)/n**(t-k)
        close(perm(n, k)/n**k*expected, perm(n, t)/n**t)
        for names in combinations(range(n), k):
            for flips in product(range(2), repeat=k):
                source = {i: diff[::1-2*(b ^ target[i])] for i, b in zip(names, flips)}
                probability = branch*prod(right if b == 0 else 1-right for b in flips)
                coherent = np.zeros(len(at))
                for slots in permutations(range(t), k):
                    term = np.zeros(len(at))
                    for spare in permutations(sorted(set(range(n))-set(names)), t-k):
                        byslot = dict(zip(slots, names))
                        it = iter(spare)
                        order = [byslot[i] if i in byslot else next(it) for i in range(t)]
                        assert tuple(order.index(h) for h in names) == slots
                        for bits in product(range(2), repeat=t):
                            loc = tuple(2*i+b for i, b in zip(order, bits))
                            term[at[loc]] = (prod(source.get(i, common)[b]
                                                for i, b in zip(order, bits)) /
                                              sqrt(perm(t, k)*n**(t-k)))
                    coherent += term
                    # Negative control retains which slots contained the samples.
                    wrong += probability*np.outer(term, term)
                close(coherent @ coherent, expected)
                gram += probability*np.outer(coherent, coherent)
    norm = perm(n, t)/n**t
    close(np.trace(gram), norm)
    close(np.trace(wrong), norm)
    if t == 2:
        swap = [at[q[::-1]] for q in indices]
        close(np.trace(gram[:, swap]), norm)
        assert np.trace(wrong[:, swap]) < .9*norm
    return gram, np.linalg.norm(gram-wrong)


def matrices():
    lo, hi, w, mu, right, cov, kappa, gamma = distribution(.5)
    n = 4
    # SWAP expectation of two independent one-copy simulations.
    avg = np.kron(np.full((n, n), 1/n), np.outer(mu, mu)) + np.kron(
        np.eye(n)/n, right*cov+(1-right)*cov[::-1, ::-1])
    print("same-table SWAP=1, independent", np.trace(avg@avg))
    total, discrepancy = 0, 0
    for t in (2, 3, 4):
        count = 0
        controls = []
        targets = list(product(range(2), repeat=n)) if t == 2 else [(0, 1, 1, 0)]
        for f in targets:
            for eta in ((0, .5, 1) if t == 2 else (.5,)):
                actual, samples, score = true_moment(f, eta, t)
                sim, error = simulated(f, eta, t)
                close(actual, sim)
                controls.append(error)
                discrepancy = max(discrepancy, np.max(np.abs(actual-sim)))
                count += samples
                if t == 2:
                    _, extra, correlated = true_moment(f, eta, t, True)
                    count += extra
                    close(correlated-score, (1-1/n)*(1-eta**2)*gamma**2)
        print(f"{t=} trace={perm(n,t)/n**t} contributions={count} "
              f"min kept-slot discrepancy={min(controls):.8f}")
        total += count
    print(f"{total=} largest entry error={discrepancy:.5g}",
          "shared flip gap at eta=1/2", (1-1/n)*.75*gamma**2)


def combine(rows, r):
    a = 0
    for i, row in enumerate(rows):
        if r >> i & 1:
            a ^= row
    return a


def replace_one(p, history, observed, coins):
    """One received sample, a blank layout and random row-selection bits."""
    def number(at, length):
        return sum(history[at+j] << j for j in range(length))
    w, width = p.width_bits, p.names+1
    m = number(0, w) if number(w, w) >= 4 else 0
    rows = [number(2*w+i*width, width) for i in range(m)]
    affine = combine(rows, coins)
    # Address zero tests the constant leading coordinate of the tag.
    return (number(p.start, p.D) ^ (affine & ~1),
            observed ^ history[-1] ^ (affine & 1))


def signed():
    p = HashBody(3, [c for c in alphabet(3) if c != (1, 2, -3)])
    assert [x for x in range(8) if p.verified(x)] == [4]
    neg, blank = HashBody(3, alphabet(3)), HashBody(3, ())
    tag = p.field.tag(4, p.t)
    total = passed = shifted = 0
    rng = Random(1780)
    for m, v, active in [(0, 4, ()), (1, 4, (9,)), (1, 4, (8,)),
                         (2, 4, (9, 2)), (2, 4, (8, 2)),
                         (3, 4, (2, 4, 9)), (3, 4, (2, 4, 8)), (3, 1, (2, 4, 8))]:
        hashes = active + tuple(rng.randrange(16) for _ in range(p.q-1-len(active)))
        real = m if v >= 4 else 0
        live = not any(parity(row & 9) for row in hashes[:real])
        for z in (0, 1):
            coverage = np.zeros((1 << real, 1 << p.D), int)
            for h in range(1 << p.D):
                y = p.history(m, v, hashes, h, z)
                truth = z ^ parity(tag & h)
                # Arbitrary on dead, biased on live. Keep the received
                # bit fixed when checking cancellation over row choices.
                observed = truth ^ int((h & 3) == 1 or not live)
                score = 0
                for r in range(1 << real):
                    newmask, label = replace_one(blank, y, observed, r)
                    coverage[r, newmask] += 1
                    score += 1-2*(label ^ parity(tag & newmask))
                    shifted += 1
                assert score == ((1 << real)*(1-2*(truth ^ observed)) if live else 0)
                if h in (0, 17, 333, 1023):
                    for p0 in (p, neg):
                        trials = public_rows(p0, None, y)
                        for b in [0, 1]:
                            ok = verify(p0, y, b, trials[b], p0.complete(y, b, [4]))
                            assert ok == (p0 is p and live and b == truth)
                            total += 1
                            passed += ok
            assert np.all(coverage == 1)
    print(f"signed {total=} {passed=} shifts={shifted}")

    # Adversarial dead outputs can hide the entire bias if one just
    # discards the hash. A shifted mask cancels each dead history.
    pforced = F(4, p.q)+F(p.q-4, p.q**2)*sum(F(1, 2**m) for m in range(p.q))
    live = F(1, 2)
    dead = -pforced*live/(1-pforced)
    assert -1 <= dead < 0 and pforced*live+(1-pforced)*dead == 0
    assert pforced == F(1279, 2048)
    print("unique", pforced, "dead", dead, "stripped score", 0,
          "shifted score", pforced*live)


if __name__ == "__main__":
    matrices()
    signed()
