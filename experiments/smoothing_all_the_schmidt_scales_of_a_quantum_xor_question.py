"""Test a common log-sine vector on the two orientations of a weighted tensor."""
from math import log, pi, sqrt, sin, cos

import numpy as np


def profile(lo, d):
    H = log(d/lo)
    c = .5 + 1j*pi/H
    points = np.maximum(np.arange(d+1), lo)
    primitive = (sqrt(2*lo/H)*np.exp(c*np.log(points/lo))/c).imag
    v = np.diff(primitive)
    assert np.linalg.norm(v) <= 1+1e-12 and v.min() >= -1e-12
    return v/np.linalg.norm(v)


def overlap(v, num, den):
    # Unit intervals and their scaled copies. Partition the common part
    # by both sets of endpoints, using exact integer multiples of 1/den.
    d = len(v)
    endpoints = np.union1d(den*np.arange(d+1), num*np.arange(d+1))
    ends = endpoints[endpoints <= min(num,den)*d]
    i, j = ends[:-1]//den, ends[:-1]//num
    lengths = np.diff(ends)/den
    assert np.max(np.bincount(i, lengths)) <= 1+1e-12
    assert np.max(np.bincount(j, lengths)) <= num/den+1e-12
    return np.sum(lengths*v[i]*v[j])/sqrt(num/den)


def check(r, lo, v):
    # Hermitian exchange between |00> and sum_i |ii>/sqrt(r).
    # Orientation X,Y has bounded row, column. X',Y' use the other bounds.
    e = np.eye(r+1)
    W = [np.outer(e[i],e[0]) for i in range(1, r+1)]
    X = W + [w.T/sqrt(r) for w in W]
    Y = [w/sqrt(r) for w in W] + [w.T for w in W]
    ratio = [(1,r)]*r + [(r,1)]*r
    scale = [sqrt(a/b) for a,b in ratio]
    for a,b in ((X,Y),([y/t for y,t in zip(Y, scale, strict=True)],
                       [x*t for x,t in zip(X, scale, strict=True)])):
        # The following loop checks each sum directly on the chosen orientation.
        assert np.allclose(sum(x@x.T for x in a), e)
        assert np.allclose(sum(y.T@y for y in b), e)
    T = sum(np.kron(x,y) for x,y in zip(X,Y))
    assert np.linalg.norm(T-T.T) < 1e-13
    assert abs(np.linalg.norm(T/2, ord="nuc")-1) < 1e-12
    assert abs(np.trace(T@T)/2-1) < 1e-12
    H, shift = log(len(v)/lo), log(r)
    lower = 1-.5*(4*(.5+pi/H)/lo+pi*shift/H)**2
    continuous = (1-shift/H)*cos(pi*shift/H)+sin(pi*shift/H)/pi
    entry = {key:overlap(v,*key) for key in set(ratio)}
    assert abs(entry[1,r]-entry[r,1]) < 1e-12
    response = sum(entry[k]*np.kron(x,y) for k,x,y in zip(ratio,X,Y))
    score = np.trace(response@T)/2
    assert 1/sqrt(r) < lower <= score <= 1
    assert abs(score-continuous) <= 4*(.5+pi/H)/lo
    print(f"r={r} profile {score:.8f} lower {lower:.8f} flat {1/sqrt(r):.8f}")


if __name__ == "__main__":
    v = profile(256, 2**18)
    for r in (2,3,5,7):
        check(r, 256, v)
    for a,b in ((3,5), (7,13), (8,3)):
        assert abs(overlap(v,a,b)-overlap(v,b,a)) < 1e-12
    print("both orientations and non-integral ratios pass")
