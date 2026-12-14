"""Public closeness via the whole attempt including the failure and hidden index."""
from itertools import combinations
from math import asin, ceil, comb, log2, sqrt
from random import Random

import numpy as np

from sidon_interfaces import multiply
from what_two_visible_cubic_labels_can_certify import Observer, Source


def grover_probability(p, length):
    t = asin(sqrt(p))
    return float(np.mean(np.sin(t*(2*np.arange(length)+1))**2))


def attempt(p, images, length):
    """Basis 0 = reject. Basis i+1 stores (i, graph(images[i])).
    Their span is invariant for these lower-bound input rotations.
    """
    size = len(images)
    blank = np.eye(size + 1, dtype=complex)[0]
    target = np.r_[0, np.exp(.37j*np.arange(size))/sqrt(size)]
    # Extra phases depend only on the index. The indicator-polynomial
    # lower bound permits omitting them as well.
    v = np.stack([blank, target], axis=1)
    ortho = v @ v.conj().T
    t, u = sqrt(1-p), sqrt(p)
    oracle = np.eye(size+1) - ortho + v @ np.array([[t, -u], [u, t]]) @ v.conj().T
    assert np.linalg.norm(oracle.conj().T @ oracle - np.eye(size+1)) < 1e-12
    assert np.linalg.norm(oracle-np.eye(size+1), ord=2) <= sqrt(2*p) + 1e-12
    flip = np.diag([1]+[-1]*size)
    state = oracle @ blank
    arms = []
    for _ in range(length):
        arms.append(state)
        state = oracle @ (flip @ (oracle.conj().T @ (flip @ state)))
    out = np.stack(arms).ravel()/sqrt(length)
    labels = [None, *images]*length
    s = grover_probability(p, length)
    per_site = (abs(out.reshape((length, size+1))[:, 1:])**2).sum(0)
    assert np.max(abs(per_site - s/size)) < 1e-13
    return out, labels


def walk(psi, labels, near, r, times):
    """Retain every sample register and every clock. Direct coin reflections."""
    words = np.indices((len(psi),)*r)
    state = np.prod(psi[words], axis=0)
    cache = {(x,y): near(x, y) for x in set(labels) for y in set(labels)
             if x is not None and y is not None}
    array = np.array([[cache.get((x,y), False) for y in labels] for x in labels])
    edges = {(i,j): array[words[i], words[j]] for i,j in combinations(range(r), 2)}
    marked = np.logical_or.reduce(list(edges.values()))
    mu = np.sum(abs(state[marked])**2)
    free = state * ~marked
    amp = np.repeat(free[None, ...], r, axis=0)/sqrt(r)
    energy = 0
    for i in range(r):
        x = np.moveaxis(free, i, 0)
        e = x-np.multiply.outer(psi, np.tensordot(psi.conj(), x, axes=(0,0)))
        untouched = np.zeros_like(marked)
        for edge, tests in edges.items():
            if i not in edge:
                untouched |= tests
        witness = np.sum(abs(state[marked & ~untouched])**2)
        norm = np.sum(abs(e)**2)
        assert norm < witness+1e-12
        energy += norm
    assert energy <= 2*mu+1e-12
    total = np.zeros_like(amp)
    prob = []
    for j in range(1, max(times)+1):
        total += amp
        if j in times:
            accepted = np.sum(abs(total/j)**2)
            assert accepted <= min(1-mu, r/(mu*j*j))+1e-10
            assert accepted >= 1-mu-8*mu*j*j/(3*r)-1e-10
            prob.append(accepted)
        base = 2*np.mean(amp, axis=0) * ~marked - amp
        amp[:] = base
        for i, part in enumerate(amp):
            x = np.moveaxis(part, i, 0)
            x[:] = 2*np.multiply.outer(psi, np.tensordot(psi.conj(), x, axes=(0,0)))-x
    assert abs(np.sum(abs(amp)**2)+mu-1) < 1e-10
    return mu, np.array(prob)


def regular(s, c, times):
    """Two samples. Basis FF,SF,FS,SS-near,SS-far and the two refresh directions."""
    a, b = sqrt(1-s), sqrt(s)
    v = np.array([a*a, a*b, a*b, b*b*sqrt(c), b*b*sqrt(1-c)])
    p = np.kron(np.full((2,2), .5), np.diag([1,1,1,0,1]))
    q = np.zeros_like(p)
    for i in range(2):
        left = [5*i, 5*i+1+i]
        right = [5*i+2-i, 5*i+3, 5*i+4]
        q[np.ix_(left, left)] = np.outer([a,b], [a,b])
        row = [a, b*sqrt(c), b*sqrt(1-c)]
        q[np.ix_(right, right)] = np.outer(row, row)
    assert np.linalg.norm(q@q-q) < 1e-12
    step = (2*q-np.eye(10)) @ (2*p-np.eye(10))
    psi = p @ np.tile(v/sqrt(2), 2)
    total = 0
    probs = []
    for j in range(1, max(times)+1):
        total = total+psi
        if j in times:
            probs.append(np.linalg.norm(total/j)**2)
        psi = step @ psi
    return np.array(probs)


def calibrate(s):
    return sum(comb(1024, k)*s**k*(1-s)**(1024-k) for k in range(192, 1025))


def test_small():
    source = Source(3, 1, Random(3))
    reader = Observer(3, source.evaluate)
    choices = list(range(64))
    # The same public chart and work indices. One physical index per row.
    times = [1, 2, 8, 17]
    for m in (2, 8, 64):
        for p, length in [(1/36,8), (1.,1)]:
            if m == 64:
                points = choices
            else:
                points = [source.mix((a+8*multiply(2,a,3,11)) ^ source.offset, True)
                          for a in range(m)]
            c = sum(reader.near(x,y) for x in points for y in points)/m**2
            assert c == (22/64 if m == 64 else 1/m)
            images = points*(64//m)
            psi, labels = attempt(p, images, length)
            mu, direct = walk(psi, labels, reader.near, 2, times)
            s = grover_probability(p, length)
            assert abs(mu-c*s*s) < 1e-12
            assert max(abs(direct-regular(s,c,times))) < 1e-11
            print('full', len(psi), m, 'mark', round(float(mu),10),
                  'spread', tuple(round(float(x),10) for x in direct))
    # Nonuniform and non-transitive, including a three-slot essentiality check.
    for labels0 in ([0,0,0,1,5], [1,2,6,7,3,3]):
        psi, labels = attempt(.25, labels0, 2)
        mu, direct = walk(psi, labels, reader.near, 3, times)
        print('unequal', labels0, round(float(mu),9), round(float(direct[-1]),9))


def test_large():
    # Compress by regularity, without allocating a 62-bit field table.
    d, k = 31, 8
    r, J = 2, 512
    q = 1 << d
    p = (2*d)**-2
    L = 1 << ceil(log2(1/sqrt(p)))
    s = grover_probability(p,L)
    c0 = (3*q-2)/q**2
    assert c0 < 1/(2**24*k) and s >= .25
    calls = (2*L-1)*(1024+r+2*(J-1))
    for c in (c0, 1/k):
        prob = calibrate(s)*regular(s,c,[J])[0]
        assert (prob > .95) if c == c0 else (prob < .07)
        print('compressed', 'calls',calls,'s',round(s,10),
              'C',f'{c:.10g}','reports',f'{prob:.10g}')


if __name__ == '__main__':
    test_small()
    test_large()
