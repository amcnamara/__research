"""Exact and finite checks of the joint forced sign, without word extraction."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from charging_free_extensions_to_orient_public_signed_clauses import rank
from masking_and_unmasking_every_flip_of_a_public_decoder import (
    HashBody, close, parity, public_rows, signs, verify, walsh
)


def load_check():
    # All widths on the same constant-size sources, all H at widths <= 4.
    # The histogram gives the force probability exactly, including empty buckets.
    summary = []
    count = 0
    for S in (list(range(8)), [0, 1, 2, 3, 4, 7], [1, 2, 4, 7], [0, 4, 5]):
        body = HashBody(6, literal_set(S))
        assert [x for x in range(64) if body.verified(x)] == [56+x for x in S]
        assert rank([body.field.tag(56+x, body.t) for x in S]) == len(S)
        W = len(S)
        Y = signs(8)
        phi = Y[:, S].mean(axis=1)
        for m in range(5):
            Q = 1 << m
            mu = W/Q
            H = np.array(list(product(range(8), repeat=m)), dtype=int).reshape(8**m, m)
            count += len(H)
            b = np.zeros((len(H), W), dtype=int)
            for i in range(m):
                b += (1-Y[H[:, i]][:, S])//2 << i
            X = np.array([(b == j).sum(axis=1) for j in range(Q)]).T
            force = np.where(X, 2.**(1-X), 0.)
            F = force.mean(axis=1)
            root = np.sqrt(F).mean()
            inside = np.sqrt(force).mean()
            assert root >= inside-1.e-12
            X0 = np.zeros((len(H), Q), dtype=int)
            for i in range(m):
                X0 ^= H[:, i, None]*((np.arange(Q) >> i) & 1)
            coeff = phi[X0]
            close(coeff @ signs(Q), X/mu)
            alpha = mu**(-1/6)
            coeff[:, 0] = 0
            event = (abs(coeff) > alpha).any(axis=1)
            light = np.where(abs(coeff) > alpha, 0., coeff)
            Z = light @ signs(Q)
            fourth = np.mean(Z**4)
            psi = np.where(abs(phi) > alpha, 0., phi)
            d = sum((psi @ Y / 8)**4)
            distinct = (Q-1)*(Q-2)*(Q-4)
            # For a,b,c,d distinct nonzero, a,b,c independent.
            exact = ((Q-1)*np.mean(psi**4) +
                     3*(Q-1)*(Q-2)*np.mean(psi**2)**2+distinct*d)
            close(fourth, exact)
            bound = alpha**2/mu+3/mu**2+(1+1/alpha)**2/mu**3
            assert fourth <= bound+1.e-11
            assert event.mean() <= mu**(-2/3)+1.e-10
            assert root <= event.mean()+sqrt(16*fourth+2**(1-mu/2))
            summary.append((root-inside, W, m, root, inside, fourth))
    delta, W, m, root, inner, fourth = max(summary)
    print('load matrices', count, 'max root gap', W, m, np.round([root, inner, delta], 8))

def literal_set(selected):
    # Free first three bits. Force three true bits and forbid excluded triples.
    fixed = [(i, 1*a, 2*b) for i in (4, 5, 6) for a, b in product((-1, 1), repeat=2)]
    return fixed + [tuple((i+1)*(-1)**((v >> i) & 1) for i in range(3))
                    for v in range(8) if v not in selected]


def dual_masks(tags):
    # Construct physical public masks for every prescribed word-sign vector.
    basis = {}
    for t in range(max(tags).bit_length()):
        col = sum((a >> t & 1) << i for i, a in enumerate(tags))
        y = 1 << t
        while col:
            j = col.bit_length()-1
            if j not in basis:
                basis[j] = (col, y)
                break
            c, b = basis[j]
            col ^= c
            y ^= b
    assert len(basis) == len(tags)
    masks = []
    for pattern in range(1 << len(tags)):
        p, y = pattern, 0
        while p:
            c, b = basis[p.bit_length()-1]
            y ^= b
            p ^= c
        assert all(parity(t & y) == (pattern >> i & 1) for i, t in enumerate(tags))
        masks.append(y)
    return masks


def small_matrix():
    # Exhaust the support of the actual mask on seven surviving source words.
    words = [56+x for x in range(7)]
    body = HashBody(6, literal_set(range(7)))
    tags = [body.field.tag(x, body.t) for x in words]
    masks = dual_masks(tags)
    # Third active row duplicates the parity of the first two.
    label = [sum(parity(row & x) << i for i, row in enumerate([1, 2, 3])) for x in words]
    degrees = []
    G = np.zeros((len(masks), 8))
    alive = Counter()
    for b in range(8):
        bucket = [i for i, y in enumerate(label) if y == b]
        if not bucket:
            degrees.append(0.)
            continue
        degrees.append(2.**(1-len(bucket)))
        for n, h in enumerate(masks):
            obs = {(-1)**parity(h & tags[i]) for i in bucket}
            G[n, b] = next(iter(obs)) if len(obs) == 1 else 0
            alive[len(obs)] += 1
    close(np.mean(G**2, axis=0), np.array(degrees))
    close(G.T @ G / len(masks), np.diag(degrees))
    tested = 0
    scores = []
    for loc in product(range(3), repeat=3):
        ls = [2**loc.count(i) for i in range(3)]
        R, S, D = ls
        def combine(u, v, z):
            work = [u, v, z]
            out = 0
            for i, p in enumerate(loc):
                out |= (work[p] & 1) << i
                work[p] >>= 1
            return out
        ids = np.array([combine(*x) for x in product(range(R), range(S), range(D))]).reshape(ls)
        signed = G[:, ids]
        ds = np.array(degrees)[ids]
        F = ds.mean()
        alpha = np.sqrt(F+ds.mean(axis=(1, 2)))
        beta = np.sqrt(F+ds.mean(axis=(0, 2)))
        weight = alpha[:, None]*beta
        blocks = np.einsum('xuvz,tz->xtuv', signed/weight[None, :, :, None], walsh(D))
        v = ds.mean(axis=2)/weight**2
        close(np.mean(blocks**2, axis=0), v)
        assert v.sum(axis=0).max() <= R/F+1.e-12 and v.sum(axis=1).max() <= S/F+1.e-12
        w = np.arange(D)
        packed = (signed/weight[None, :, :, None])[:, :, :, w[:, None] ^ w]
        packed = packed.transpose(0, 1, 3, 2, 4).reshape(len(G), R*D, S*D)
        trans = np.kron(np.eye(R), walsh(D)) @ packed @ np.kron(np.eye(S), walsh(D))
        true = np.einsum('xtuv,ts->xutvs', blocks, np.eye(D))*sqrt(D)
        close(trans, true.reshape(trans.shape))
        # p = 2, test the tensor variance charge on the true joint law.
        gram = blocks @ blocks.swapaxes(-1, -2)
        Y = np.sum(gram**2, axis=(1, 2, 3))
        grad = 4 * gram @ blocks
        raw = np.einsum('xtuv,tz->xuvz', grad, walsh(D))/weight[None, :, :, None]
        var = Y.var()
        cost = 4*np.mean(np.sum(raw**2, axis=(1, 2, 3)))
        assert var <= cost+1.e-10
        assert np.mean((Y-Y.mean())**4) <= 9**8*var**2+1.e-10
        packed2 = packed @ packed.swapaxes(-1, -2)
        close(np.sum(packed2**2, axis=(1, 2))/D**2, Y)
        tested += len(G)
        scores.append(var/cost)
    print('weighted matrices', tested, 'loads', degrees, 'variance fractions', np.round(
        [min(scores), max(scores)], 8), 'one/two signs', sorted(alive.items()))


def affine_source(k):
    return [(3*i+1, (3*i+2)*a, (3*i+3)*b)
            for i in range(k) for a, b in product((-1, 1), repeat=2)]


def bell():
    # Sender owns the high bit, initially half of Phi+, and transmits it.
    H = np.kron(walsh(2), np.eye(2))
    CX = np.eye(4)[[0, 1, 3, 2]]
    V = H @ CX
    init = V.T[:, 0]
    X = np.eye(2)[::-1]
    Z = np.diag([1, -1])
    encoded = []
    for hi, lo in product((0, 1), repeat=2):
        U = np.kron(np.linalg.matrix_power(X, lo) @ np.linalg.matrix_power(Z, hi), np.eye(2))
        pair = V @ U @ init
        assert np.argmax(abs(pair)) == 2*hi+lo
        close(U.T @ V.T @ pair, init)
        encoded.append(pair)
    close(np.array(encoded).T @ encoded, np.eye(4))
    return np.argmax(abs(np.array(encoded)), axis=1)


def window(m, r, d):
    # All boundary costs in one upper protocol. Number sites from zero.
    k = m*r
    pay = [0]*k
    def transfer(i, j, q):
        for l in range(min(i, j)+1, max(i, j)+1):
            pay[l] += q
    # Aggregate each packet. In a separate stage route the d skipped bits.
    loc = [i*r for i in range(m)]
    for t in loc:
        transfer(t, t+r-1, 1)
    for i in range(d):
        transfer(loc[i], loc[d-1], 1)
    s = (m+d)//2
    if d:
        transfer(loc[d-1], loc[s], 1)
    # Relaying from either end, pairing the bits in flight at each group.
    for i in range(d, s):
        transfer(loc[i], loc[i+1], (i-d+2)//2)
    for i in range(m-1, s, -1):
        transfer(loc[i], loc[i-1], (m-i+1)//2)
    n = k//2
    pairs = [pay[i]+pay[n+i] for i in range(n)]
    assert min(pairs)*n <= sum(pay)
    assert sum(pairs) <= sum(pay)
    return sum(pay), min(pairs), max(pairs)

def rank_law(q, h):
    mass = {0: Fraction(1)}
    total = Fraction()
    branch = Fraction()
    for m in range(q):
        freq = Fraction(q-4, q*q)+(Fraction(4, q) if m == 0 else 0)
        post = Counter()
        for l, w in mass.items():
            consistent = Fraction(1 << l, 1 << m)
            X = 1 << (h-l)
            total += freq*w*consistent*Fraction(1, 1 << (X-1))
            if l == m == h:
                branch += freq*w
            stay = Fraction(1 << l, 1 << h)
            post[l] += w * stay
            if l < h:
                post[l+1] += w * (1-stay)
        mass = post
        assert sum(mass.values()) == 1
    return total, branch


def delivery():
    rng = Random(3948)
    body = HashBody(6, affine_source(2))
    q = body.q
    words = [x for x in range(64) if body.verified(x)]
    assert words == [x for x in range(64) if x & 9 == 9]
    tags = [body.field.tag(x, body.t) for x in words]
    assert rank(tags) == 16 and q == 8
    decoder = bell()
    # A real invertible 4-by-4 restriction with non-diagonal entries.
    allowed = [i for i in range(64) if not (i & 9)]
    while True:
        cols = rng.choices(allowed, k=4)
        if rank(cols) == 4:
            break
    def image(x):
        return sum(parity(x & c) << j for j, c in enumerate(cols))
    order = sorted(words, key=image)
    assert list(map(image, order)) == list(range(16))
    tag = [body.field.tag(x, body.t) for x in order]
    mask = rng.randrange(1 << body.D)
    polarity = 1
    answers = np.array([(-1)**(parity(x & mask) ^ polarity) for x in tag])
    # Omit the two low bits, e.g. 00 means low-order positions 0 and 1.
    coins = np.array(list(product([-1, 1], repeat=4)))
    samples = []
    for z in range(4):
        signed = answers[z*4:z*4+4]
        majority = np.where(coins @ signed < 0, -1, 1)
        response = coins*majority[:, None]
        samples.append(response*signed)
        # Purify the 16 shared sign choices, apply the product of both
        # local sign phases, uncopy the table and Walsh back.
        for i in range(4):
            state = walsh(16) @ (response[:, i]/4)
            close(state[0], response[:, i].mean())
            close(np.sum(abs(state)**2), 1)
    mapped = np.concatenate(samples, axis=1)
    close(mapped.mean(), 3/8)
    totals = []
    verified = 0
    for pins in range(1 << 12):
        raw = [(pins >> (3*i)) & 7 for i in range(4)]
        row = [(a << 1) | (s & 3) | ((s & 4) << 2) for a, s in zip(cols, raw)]
        row += [7, 16, 33]
        hist = body.history(4, 4, row, mask, polarity)
        # Aggregate directly from the public pin indices, checking both labels.
        j0 = 2*body.width_bits
        rhs = [sum(hist[j0+i*7+j] for j in (0, 1, 4)) % 2 for i in range(4)]
        high = int(decoder[rhs[2]+2*rhs[3]])
        b = rhs[0]+2*rhs[1]+4*high
        assert all(not (parity(c >> 1 & order[b]) ^ (c & 1)) for c in row[:4])
        totals.append(int(mapped[:, b].sum()))
        if pins % 127 == 0:
            for bit, request in enumerate(public_rows(body, None, hist)):
                assert all(request[j][1:] == (1+t, 1+t) for j, t in enumerate(hist))
                x = body.complete(hist, bit, [order[b]])
                assert verify(body, hist, bit, request, x) == (answers[b] == (-1)**bit)
                verified += 1
    avg = Fraction(sum(totals), 16*len(totals))
    assert avg == Fraction(3, 8)
    forced, event = rank_law(q, 4)
    print('forward', len(totals)*16, 'trials', verified, 'mean', avg, 'force', forced,
          'selected', event, 'conditional', avg*event/forced)
    # If a full copy of each private bit were at the median too,
    # the same selected branch would score one with no delivery.
    print('unpaid copies', event/forced)
    print('window price on the same line', [window(4, 3, d) for d in range(4)])
    # Large accounting only. Use prefix counts, no simulation at these sizes.
    for m in (128, 512, 2048):
        r = m//2 + 1
        d = 2*(m.bit_length()-1)
        paid, low, high = window(m, r, d)
        leading = Fraction(r*(m-d)**2, 8)
        assert 0 <= paid-leading <= 3*r*m
        print('clock', m, r, d, 'paid', paid, 'median', leading, 'edge pair', low, high)


if __name__ == '__main__':
    load_check()
    small_matrix()
    delivery()
