"""Retain every short history coherently. Compare both corrected disclosures.

The test uses exact signs for the entire file law, and floating-point matrix
arithmetic for the rotations, trace norm and literal inverse circuits.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, cos, pi, sin, sqrt

import numpy as np

from rewinding_a_known_caller_with_live_affine_prism_slots import (
    Active, Released, Transcript, demand,
)


def circulant(first, size):
    return [sum(1 << (first+(i+j)%size) for j in range(3)) for i in range(size)]


def image(rows, e):
    return sum(((e & r).bit_count() & 1) << i for i, r in enumerate(rows))


def schedules(n, t):
    return [sum(1 << i for i in c) for k in range(t+1) for c in combinations(range(n), k)]


def limit(p, loss):
    assert 0 <= loss <= 1 and 0 < p <= 1
    return (p*loss + sqrt((p*loss)**2+4*p*(1-p)*(1-sqrt(1-loss))**2))/2


def check_trace(arms, histories, theta):
    # The entire visible file can be dephased before correcting the
    # external rank. Every file block then has the same Gram matrix.
    n = len(histories)
    signs = np.array([arms.get(a, 0) for a in histories])
    left, right = [np.flatnonzero(signs == s) for s in (1, -1)]
    assert len(left) == len(right) == 4
    flags = np.column_stack((np.cos(theta*signs), np.sin(theta*signs)))
    rho = (flags @ flags.T)/n
    loss = (1 - n*np.mean(rho[left, right]))/2
    assert abs(loss-sin(theta)**2) < 1e-12
    p = 8/n
    delta = np.abs(np.linalg.eigvalsh(rho - 1/n)).sum()/2
    # Projection isolates the two arms. Its mass is unchanged in BOTH laws.
    take = np.r_[left, right]
    selected = rho[np.ix_(take, take)]
    assert abs(np.trace(selected)-p) < 1e-12
    conditioned = np.abs(np.linalg.eigvalsh(selected/p - 1/8)).sum()/2
    assert abs(conditioned-loss) < 1e-12 and p*loss <= delta+1e-12
    assert abs(limit(p, loss)-delta) < 1e-12
    assert np.max(np.abs(np.diag(rho)-1/n)) < 1e-12
    return p, loss, delta


def arbitrary_flags():
    # Non-real, unordered and generally nonorthogonal errors. The pairs
    # need equal probabilities within each pair, not across different pairs.
    rng = np.random.default_rng(140071)
    gap = 1.
    for n in range(2, 34):
        for k in range(1, n//2+1):
            ranks = rng.integers(1, 10, size=n)
            ranks[k:2*k] = ranks[:k]
            prob = ranks/ranks.sum()
            p = prob[:2*k].sum()
            flags = rng.normal(size=(n, 5))+1j*rng.normal(size=(n, 5))
            flags /= np.linalg.norm(flags, axis=1)[:, None]
            v = np.sqrt(prob)
            gram = (flags @ flags.conj().T) * np.outer(v, v)
            loss = np.linalg.norm((flags[:k]-flags[k:2*k])*v[:k, None])**2/(2*p)
            delta = np.abs(np.linalg.eigvalsh(gram-np.outer(v, v))).sum()/2
            gap = min(gap, delta-limit(min(p, 1), loss))
    assert gap >= -1e-12
    print("unequal weights, complex Gram comparisons", sum(n//2 for n in range(2, 34)), gap)


def walsh(z):
    # Apply the actual full Walsh transform on the seed, leaving the flag.
    step = 1
    a = z.copy()
    while step < len(a):
        v = a.reshape(-1, 2, step, 2)
        left, right = v[:,0].copy(), v[:,1].copy()
        v[:,0], v[:,1] = left+right, left-right
        step *= 2
    return a/sqrt(step)


def disclosure(theta, h, mark, representative, direction, files, parity, initial):
    # V rotates the flag, supplies the marked phase, transforms each seed
    # bit, then writes the full file on clean ancillas. Evaluate V^* D V.
    angle = (1-2*h)*theta*direction
    c, s = np.cos(angle), np.sin(angle)
    col = initial.copy()
    col[:,0] = initial[:,0]*c-initial[:,1]*s
    col[:,1] = initial[:,0]*s+initial[:,1]*c
    sign = 1-2*h*mark
    seed = walsh(col*sign[:,None])
    # File arcs XOR into zero and back to zero after the diagonal.
    w = files ^ h
    delta = 1-2*(parity[w & representative] ^ (h & representative))
    assert not (w ^ files ^ h).any()
    seed *= delta[:,None]
    col = walsh(seed)*sign[:,None]
    post = col.copy()
    post[:,0] = col[:,0]*c+col[:,1]*s
    post[:,1] = -col[:,0]*s+col[:,1]*c
    return post


def proof_of_sign():
    # One 16-position, t=2 layout with the first position marked.
    rows = circulant(0, 9)+circulant(9, 7)
    n = len(rows)
    assert all(r.bit_count() == 3 for r in rows)
    assert all(image(rows, 1 << j).bit_count() == 3 for j in range(n))
    words = schedules(n, 2)
    to_word = {image(rows, a):a for a in words}
    assert len(to_word) == len(words) == 137
    seeds = np.arange(1 << n)
    parity = np.array([x.bit_count() & 1 for x in range(1 << n)], dtype=np.int8)
    span = [i for i in range(1 << n) if not image(rows, i)]
    assert sorted(a.bit_count() for a in span) == [0,6,6,6]
    toggle = next(a for a in span if a & 1)
    files = np.zeros_like(seeds)
    for i,r in enumerate(rows):
        files ^= ((seeds >> i) & 1)*r
    assert set(Counter(files.tolist()).values()) == {4}
    assert not set(files.tolist()) & set((files ^ 1).tolist())

    # Live private prefix replies coherently with M a. For comparison a
    # known written caller can start with class h and run the ordered reads.
    # Use the parent crossing-slot test to check every fixed guess.
    mark = np.zeros(len(seeds), dtype=np.int8)
    for z,a in to_word.items():
        mark[z] = a & 1
    for h in (0,1):
        w = files ^ h
        for a in words:
            steps = [i for i in range(n) if (a >> i)&1]
            schedule = [(i,1) for i in steps]+[(0,0)]*(2-len(steps))
            prefix = 0
            written = np.zeros(len(seeds), dtype=np.int8)
            for j, minus in schedule:
                # X on the prepared Hadamard response gives just this
                # phase and restores the response after reversing the prep.
                written ^= minus*((w >> j) & 1).astype(np.int8)
                if minus:
                    prefix ^= image(rows, 1 << j)
            assert prefix == image(rows, a)
            actual = parity[seeds & prefix] ^ (h & mark[prefix])
            assert np.array_equal(actual, written)
        for guess in range(4):
            mid = Transcript((Active(0, int(files[7]) ^ (guess & 1), guess & 1), None))
            out = Transcript(replies=(Released(0, 0, mid.slots[0].word, h, 0),))
            needed, used = demand(mid, out, 0, 0)
            assert (needed, used) == (h, 1)
    print("ranks, seeds, signed comparisons",len(words), len(seeds), 2*len(words)*len(seeds))
    left = [0,4,8,16]
    for target in (259,385):
        e = to_word[target]  # for the audit, never for selecting the initial arm
        beta = e & 1
        pair = [a ^ e for a in left]
        assert all(a in words for a in pair) and not set(left)&set(pair)
        arms = {a:1 for a in left} | {a:-1 for a in pair}
        direction = np.zeros(len(seeds), dtype=np.int8)
        for a,d in arms.items():
            direction[image(rows, a)] = d
        initial = np.zeros((len(seeds),2))
        # One retained rank per pair. A direct sum over these four tests
        # computes the success for the entangled initial register.
        representative = e ^ toggle
        assert image(rows, representative) == target and (representative ^ e)&1
        for angle in (0, pi/16, pi/8, pi/6, pi/4, pi/2):
            v = check_trace(arms, words, angle)
            d = check_trace(arms, words+[1 << 15]*(256-len(words)), angle)
            success = 0.
            for a in left:
                initial[image(rows, a),0] = 1.
                u, z = (disclosure(angle, h, mark, representative, direction,
                                   files, parity, initial) for h in (0,1))
                a2 = image(rows, a) ^ target
                assert np.max(np.abs(u[a2]-[cos(2*angle), sin(2*angle)])) < 1e-12
                assert np.max(np.abs(z[a2]-(-1)**beta*np.array([cos(2*angle),-sin(2*angle)]))) < 1e-12
                success += np.linalg.norm((u+(-1)**beta*z)/2)**2/len(left)
                initial[image(rows, a),0] = 0.
            assert abs(success-(1-2*d[1])**2) < 1e-12
            print("target, tag, rotation, trace regular/dyadic, decoder",
                  target, beta, angle, v[2], d[2], success)


def growing():
    # A single regular circulant, and the affine kernel with a nontrivial
    # marked projection. All short addresses are unique for every multiple.
    for n in (24, 48, 120, 240, 2400):
        t = n//8
        kernel = [sum(i << j for j in range(0,n,3)) for i in (0,3,5,6)]
        assert all(not image(circulant(0,n), a) for a in kernel)
        assert min(a.bit_count() for a in kernel[1:]) == 2*n//3
        ball = sum(comb(n,a) for a in range(t+1))
        # Insert a mandatory reserved bit and choose the remaining slots
        # freely on t-2 coordinates away from the two possible marked tests.
        p = F(2**(t-1),ball)
        assert p < F(1,10)
        print("growing N, union fraction, half-failure trace",
              n,float(p),limit(float(p),sin(pi/8)**2))


if __name__ == "__main__":
    proof_of_sign()
    arbitrary_flags()
    growing()
