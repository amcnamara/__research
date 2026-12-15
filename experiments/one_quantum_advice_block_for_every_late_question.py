"""One approximation on all copies of the actual selected flag law."""

from fractions import Fraction
from itertools import product
from math import comb, log2, sqrt

import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import cubes, signs
from checking_joint_advice_against_a_fresh_pair_of_masks import charge


def h2(t):
    return -t*log2(t)-(1-t)*log2(1-t)


def many(a, n):
    out = a
    for _ in range(1, n):
        out = np.kron(out, a)
    return out


def sends(x, psi, S):
    # The reference has one orthogonal record per word.  The whole pure
    # advice register remains on the left throughout both sends.
    t = .1
    cost = 0.
    for cut in (1, 2):
        u = x % (1 << cut)
        v = x >> cut
        for phase in S:
            actual = 0.
            for back in (False, True):
                z = np.zeros((1 << cut, 2, psi.shape[1], 1 << (3-cut),
                              1+(1 << cut), len(x)))
                for i in range(len(x)):
                    z[u[i], 0, :, v[i], 0, i] = sqrt((1-t)/len(x))*psi[i]
                    z[u[i], 1, :, v[i], 1+u[i], i] = (
                        sqrt(t/len(x))*psi[i]*(phase[i] if back else 1))
                assert abs(np.linalg.norm(z)-1) < 1e-12

                def entropy(edge):
                    axes = edge+[i for i in range(z.ndim) if i not in edge]
                    w = z.transpose(axes).reshape(int(np.prod([z.shape[i] for i in edge])), -1)
                    p = np.linalg.svd(w, compute_uv=False)**2
                    p = p[p > 1e-14]
                    return -p@np.log2(p)

                info = entropy([3, 5])+entropy([3, 4])-entropy([3])-entropy([3, 4, 5])
                assert info >= -1e-12 and info < t*cut + back*h2(t)+1e-12
                actual += info/2
            cost += actual/len(S)
            # After clearing the message, each reference block has the
            # signed overlap times the unchanged advice norm.
            reply = 2*sqrt(t*(1-t))*phase*(psi**2).sum(1)
            assert np.allclose(reply*phase, .6)
    assert 0 < cost < 3*t+h2(t)
    print("true selected advice, all 8 questions, signed bias .6, total %.9f" % cost)


def block():
    # Three bits. The two outer flags must agree, so the two sides are correlated.
    # The advice lives at site zero and uses the cube of the WHOLE word.
    d, r, n, t = 4, .25, 3, 1
    x = np.array([0, 2, 5, 7])
    keep = (np.arange(8) & 1) == np.arange(8) >> 2
    assert np.array_equal(np.flatnonzero(keep), x)
    y = cubes(3)[x]
    S = signs(8)[:, y]
    psi = np.zeros((d, 9))
    psi[:, 0] = sqrt(1-r)
    psi[np.arange(d), 1+y] = sqrt(r)
    sends(x, psi, S)
    rho = psi[:, :, None]*psi[:, None, :]
    assert np.linalg.norm(rho[0]@rho[1]-rho[1]@rho[0]) > .6
    lam, base = np.linalg.eigh(rho.mean(0))
    lam, base = lam[::-1][:d], base[:, ::-1][:, :d]
    s = r*(1-1/d)
    assert np.allclose(lam, [1-s]+[r/d]*(d-1))
    assert abs(-lam@np.log2(lam) - (h2(s)+s*log2(d-1))) < 1e-12
    M = np.zeros((8, d, d))
    M[x] = 2*(base.T @ rho @ base)
    gamma, _ = charge(M.reshape(2, 4, d, d))
    assert abs(gamma-2*sum(np.sqrt(lam))**2) < 1e-10

    rows = np.array(list(product(range(d), repeat=n)))
    letters = np.count_nonzero(rows, axis=1)
    frame = many(psi@base, n)
    prior = many(lam, n)
    cutoff = letters <= t
    Z = sum(comb(n, j)*s**j*(1-s)**(n-j) for j in range(t+1))
    D = sum(comb(n, j)*(d-1)**j for j in range(t+1))
    assert D == cutoff.sum()
    smooth = frame*cutoff/sqrt(Z)
    assert np.allclose((frame*smooth).sum(1), sqrt(Z))
    assert np.allclose((smooth**2).sum(1), 1)
    # Noncommuting true and replacement blocks, not a positive subensemble.
    neg = 0
    vals = []
    for old, new in zip(frame, smooth):
        u, v = np.outer(old, old), np.outer(new, new)
        neg += int(np.linalg.eigvalsh(u-.01*v).min() < -1e-6)
        assert np.linalg.eigvalsh((D/Z)*np.diag(prior)-v).min() > -1e-11
        vals.append(np.trace(v@v@np.diag(1/prior)))
    assert neg == len(rows) and np.allclose(vals, D/Z)

    # One physical left process for all Walsh subsets. In the first copy
    # measure the principal/rare-mode interference for a tag picked by the public
    # masks and the left flags. All other output signs may read all idle bits.
    a, b = x[rows] & 1, x[rows] >> 1
    masks = np.array(list(product(range(8), repeat=n)))
    pol = np.prod(S[masks[:, :, None], rows.T], axis=1)
    assert np.array_equal(pol, many(S, n))
    local = (masks @ np.array([1, 3, 5]))[:, None] + a @ np.array([2, 3, 1])
    pick = local % d
    before, after = [], []
    for states in (frame, smooth):
        q = states.reshape(len(rows), d, -1)
        views = np.array([2*(q[:, 0]*q[:, i]).sum(1) for i in range(1, d)])
        views = np.vstack([views, (q[:, 0]**2).sum(1)])
        first = views[pick, np.arange(len(rows))]
        reply = np.empty((len(masks), len(rows), n))
        reply[:, :, 0] = first
        reply[:, :, 1] = (-1.)**(local + b.sum(1))
        reply[:, :, 2] = (-1.)**(masks[:, 1, None]*b[:, 0] + a[:, 1])
        out = before if states is frame else after
        for subset in product((0, 1), repeat=n):
            J = np.nonzero(subset)[0]
            idle = np.flatnonzero(np.logical_not(subset))
            value = (reply[:, :, J] * S[masks[:, None, J], rows[:, J]]).prod(2)
            out.append(value.mean())
            if states is frame:
                continue
            k = len(J)
            # Sum tr K^2 Omega^{-1} over active and actual idle records.
            actual = 0.
            for idx, rec in enumerate(rows):
                assert keep[x[rec[idle]]].all()
                actual += vals[idx]*(1/d**n)**2 / ((1/8)**k * (1/d)**len(idle))
            assert abs(actual-2**k*D/Z) < 1e-11
            assert abs(out[-1]-before[len(out)-1]) <= 2*sqrt(1-Z)+1e-12
    for score in (before, after):
        density = signs(1 << n) @ score
        assert min(density) > -1e-10 and abs(density.sum()-2**n) < 1e-10
    assert abs(before[0]-1) < 1e-12 and max(abs(np.subtract(before, after))) > .001
    print("8 question masks per copy, %d records, %d mask triples, %d subsets" %
          (len(rows), len(masks), len(after)))
    print("collision %.8f smoothed trace %.8f squared overlap %.8f" % (gamma, D/Z, Z))
    print("non-dominated by original", neg, "largest shift %.9f" %
          max(abs(np.subtract(before, after))))


def numeric(h=4097, k=12):
    # Use rational upper bounds to certify a positive charge independently
    # of any floating-point evaluation at tiny probabilities.
    n = h-k
    r = Fraction(1, h**3)
    t = Fraction(1, 1+h*h)
    theta = t*(1-t)
    # H_2(t) <= t log_2(e/t), e < 3.  D = 2^n.
    assert 3 < r*2**38 and 3 < theta*2**26
    upper = r*(n+38)
    assert upper < Fraction(6, 10**8)
    # 2^k (D-1)^2 r/D >= 2^(h-2) r.
    assert 2**(h-2)*r > 2**4058
    lower = sum(max(0, theta*(min(j,h-j)-1-2*k-52)/4-upper/2)
                for j in range(1, h))
    assert lower > Fraction(577, 10000)
    # A more accurate numerical evaluation.
    chi = h2(float(r))+n*float(r)
    price = sum(max(0, float(theta)*((min(j,h-j)-1)/2-k)
                    -h2(float(theta))-chi)/2 for j in range(1, h))
    upper_sends = (h-1)/2*(float(t)*h+h2(float(t)))
    assert lower < price <= upper_sends < .51
    print("advice upper %.13g, collision log over 4058" % float(upper))
    print("certified lower", lower, "numeric %.11f per try %.12f, send bound %.10f" %
          (price, price/2**k, upper_sends))


if __name__ == "__main__":
    block()
    numeric()
