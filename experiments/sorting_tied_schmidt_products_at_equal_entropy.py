"""Returned catalyst control.  Run with Python 3 and NumPy.

Materialize both padded products.  Independently sort via two-field runs
and compare to actual permutations, including each unmatched endpoint.
No approximation to a continuum count and no catalytic LOCC.
"""
from math import log, pi, sqrt

import numpy as np


def test_pair():
    p = np.array([1/3]*2+[1/24]*8)
    q = np.full(6, 1/6)
    return p, q


def log_moments(p):
    h = -np.log(p)
    return sum(p*h), sum(p*h*h)


def spectrum(bits, r):
    d = 1 << bits
    w = np.arange(1, d+1)
    h = log(d)
    v = np.sin(pi*(np.log(w)+1)/(h+2))**r/np.sqrt(w)
    return v/np.linalg.norm(v)


def rank_runs(v, p):
    # Sort distinct input values times each resource atom, then expand ties.
    levels, counts = np.unique(p, return_counts=True)
    a = (np.sqrt(levels[:, None])*v).flatten()
    order = np.argsort(-a, kind='stable')
    return np.repeat(a[order], np.repeat(counts, len(v))[order])


def compare(v, p, q):
    assert len(p) >= len(q)
    x = np.concatenate([sqrt(w)*v for w in p])
    y = np.zeros_like(x)
    y[:len(q)*len(v)] = np.concatenate([sqrt(w)*v for w in q])
    sx = np.argsort(-x, kind="stable")
    sy = np.argsort(-y, kind="stable")
    moved = np.empty_like(x)
    moved[sy] = x[sx]
    e = np.linalg.norm(moved-y)
    n = len(v)*len(q)
    a, b = rank_runs(v, p), rank_runs(v, q)
    assert np.max(np.abs(a-x[sx])) < 1.e-15
    assert np.max(np.abs(b-y[sy[:n]])) < 1.e-15
    end = np.linalg.norm(a[n:])
    fid = np.dot(a[:n], b)
    assert abs(np.linalg.norm(a[:n]-b)**2+end**2-e**2) < 3.e-14
    assert abs(e**2-2*(1-fid)) < 1.e-12
    # Keeping the question and catalyst product order gives no improvement.
    assert np.linalg.norm(x-y) >= e-1.e-13
    assert abs(np.dot(x, y)-np.dot(np.sqrt(p[:len(q)]), np.sqrt(q))) < 2.e-14
    return float(e), float(end), float(fid)


def controls():
    p, q = test_pair()
    a, b = log_moments(p), log_moments(q)
    assert max(abs(x[0]-log(6)) for x in (a, b)) < 1.e-14
    assert abs(a[1]-b[1]-2*log(2)**2) < 1.e-14
    for order in (1, 2):
        history = []
        for bits in (8, 12, 16, 18):
            d = 1 << bits
            h = log(d)
            v = spectrum(bits, order)
            e, end, fid = compare(v, p, q)
            assert end >= (2/(h+2))**order/sqrt(6*(h+1))
            history.append(end*h*h)
            print("padded", bits, order, f"{e:.9f}", f"{e*h*h:.6f}",
                  f"{end*h*h:.6f}", f"{fid:.9f}")
        if order == 1:
            assert history[-1] > 8
        else:
            assert history[-1] < 3
    v = spectrum(12, 2)
    e = compare(v, p, q)[0]
    for m in (2, 5, 7):
        t = np.ones(m)/m
        ee = compare(v, np.kron(p, t), np.kron(q, t))[0]
        assert abs(e-ee) < 1.e-14
    for s in (2.**-14, 2.**-80, 2.**-521):
        a, b = np.r_[(1-s)*p, s], np.r_[(1-s)*q, s]
        u, w = log_moments(a), log_moments(b)
        assert abs(u[0]-w[0]) < 1.e-14
        assert abs(u[1]-w[1]-2*(1-s)*log(2)**2) < 1.e-14
        result = compare(v, a, b)
        assert result[0] <= sqrt(1-s)*e + 1.e-14
    a, b = np.array([.5]+[.125]*4), np.full(4, .25)
    assert abs(log_moments(a)[0]-log_moments(b)[0]) < 1.e-14
    second = compare(v, a, b)[0]
    print("same pair", f"{e:.8f}", f"{second:.8f}", "three tied, three tiny controls")


if __name__ == '__main__':
    controls()
