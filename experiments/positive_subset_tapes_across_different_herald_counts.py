"""All coherent counts kept. Direct supports are actual cubic graph words."""
from fractions import Fraction
from itertools import combinations
from math import comb, prod, sqrt

import numpy as np

from sidon_interfaces import multiply


def falling(n, j):
    return prod(n-i for i in range(j))


def layers(n, t):
    """Return isometries for symmetric distinct-position successes."""
    letters = np.indices((n+1,)*t).reshape(t, -1)
    counts = (letters != n).sum(0)
    masks = np.bitwise_or.reduce(np.where(letters == n, 0, 1 << letters), axis=0)
    bases = []
    for j in range(t+1):
        rows = list(combinations(range(n), j))
        eq = np.array([sum(1 << z for z in row) for row in rows])
        indicator = (eq == masks[:, None]) & (counts[:, None] == j)
        W = indicator / sqrt(falling(t, j))
        assert np.linalg.norm(W.T @ W - np.eye(len(rows))) < 1e-11
        prev = list(combinations(range(n), j-1)) if j else []
        lower = np.array([[set(s).issubset(row) for row in rows]
                          for s in prev], dtype=float).reshape(len(prev), len(rows))
        kernel = np.eye(len(rows)) - np.linalg.pinv(lower) @ lower if j else np.eye(1)
        assert np.linalg.norm(kernel @ kernel - kernel) < 1e-11
        assert np.linalg.norm(lower @ kernel) < 1e-11
        assert abs(np.trace(kernel) - (len(rows)-len(prev))) < 1e-10
        bases.append((W, kernel))
    return counts, bases


def trace_distance(a, b):
    return np.abs(np.linalg.eigvalsh(a-b)).sum()/2


def test(t, n, p, k1, k2):
    assert t <= n//2
    q = 8
    # Literal 9-bit chart on K^2 with visible quotient shifted by 1.
    def label(x):
        a, h = x%q, x//q
        z = multiply(multiply(a, h, 3, 11), a ^ h, 3, 11) ^ 1
        return x + q*q*z

    reject = q*q*2
    graph = {label(x) for x in range(q*q)}
    assert len(graph) == 64 and 0 not in graph and reject not in graph
    words = [label(a+q*multiply(2, a, 3, 11)) for a in range(q)]
    words += sorted(graph-set(words))[:n-q]
    assert len(set(words)) == n
    # Work on their supported span, dropping only identically zero rows.
    counts, bases = layers(n, t)
    common = np.zeros((len(counts), len(counts)))
    project = np.zeros_like(common)
    for j, (W, H) in enumerate(bases):
        project += W @ H @ W.T
        prob = comb(t, j)*p**j*(1-p)**(t-j)
        common += (prob / W.shape[1])*(W @ W.T)
    assert abs(np.trace(common)-1) < 1e-10
    results = []
    for k in (k1, k2):
        # Explicitly prepare every positive tensor power in the shared basis.
        vectors = []
        for ids in combinations(range(n), k):
            literal = np.zeros(q**3)
            literal[reject] = sqrt(1-p)
            literal[[words[i] for i in ids]] = sqrt(p/k)
            assert abs(np.sum(literal[list(graph)]**2)-p) < 1e-12
            w = literal[words+[reject]]
            v = w
            for _ in range(t-1):
                v = np.kron(v, w)
            vectors.append(v)
        X = np.array(vectors)
        rho = X.T @ X / len(X)
        cross = np.linalg.norm(rho[np.ix_(counts == 0, counts == 1)])
        assert abs(cross-sqrt(t*p*(1-p)**(2*t-1)*k/n)) < 1e-11
        answer = project @ rho @ project
        expected = np.zeros_like(answer)
        for j, (W, H) in enumerate(bases):
            prob = comb(t, j)*p**j*(1-p)**(t-j)
            weight = falling(t, j) * p**j * (1-p)**(t-j) / k**j
            alpha = weight * falling(k, j) * falling(n-k, j) / falling(n, 2*j)
            assert 0 <= alpha <= prob/comb(n, j) + 1e-14
            expected += alpha * (W @ H @ W.T)
        assert np.linalg.norm(answer-expected) < 1e-10
        survived = np.trace(answer)
        loss_bound = comb(t, 2)*p*p/k + 4*t*p*k/n
        assert 1-survived <= loss_bound+1e-11
        distance = trace_distance(rho, common)
        assert distance <= sqrt(max(0,1-survived**2))+1e-10
        print('t,n,k', t,n,k,'zero-one',round(float(cross),9),
              'surviving',round(float(survived),9),'distance',round(float(distance),9))
        results.append((rho,answer))
    delta = results[0][0]-results[1][0]
    exact = trace_distance(results[0][0],results[1][0])
    dephased = trace_distance(delta*(counts[:, None] == counts),0)
    assert exact > dephased + 1e-5
    print('before and after counting',round(float(exact),9),round(float(dephased),9))


def calibration():
    d = 4097
    b = 2*d
    q = 1 << d
    N = q*q
    k = 1 << 26
    large = 1 << ((3*d-1)//2)
    p = Fraction(1,b*b)
    t = (1 << 13)*b*b//16
    assert t*p == 512
    # Each family is within 1/15 of the common reference by projection.
    for size in (k, large):
        missed = comb(t,2)*p*p/size + 4*t*p*size/N
        assert 2*missed < Fraction(1,225)
    # Public relation on the full chart, before conditioning on the promise.
    union = Fraction(1,large) + Fraction(3,q)
    assert (1 << 24)*k*union < Fraction(1,1000)
    forward = Fraction(t*N, q**3-1)
    assert forward < Fraction(1,1000)
    # These numbers are for the separation in input tails on the same tape.
    m = 3*d
    packet_count = m-1 + m*(m+1)//2
    fee = (8*6912*64*((k+1)*m*b*b)**8 * packet_count).bit_length()
    entropy = large.bit_length()-1
    assert entropy-d-fee > Fraction(1+(1+64)**2,3)
    print('analytic calls', t, 'entropy', entropy, 'fee', fee, 'large tail/p >', 64**2)


if __name__ == '__main__':
    test(3, 8, 1/8, 2, 5)
    test(2, 16, 1/36, 3, 6)
    calibration()
