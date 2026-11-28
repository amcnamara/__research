"""Exact boundary polynomials on two paths plus an independent spectator."""
from fractions import Fraction as Q
from itertools import product
from math import comb, exp, log


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def quotient(p, q):
    work = list(map(Q, p))
    result = [Q(0)] * max(0, len(p)-len(q)+1)
    while len(trim(work)) >= len(q):
        i = len(work)-len(q)
        weight = work[-1]/q[-1]
        result[i] = weight
        for j, a in enumerate(q):
            work[i+j] -= weight*a
    return trim(result), work


def gcd(p, q):
    while q:
        p, q = q, quotient(p, q)[1]
    return [Q(x)/p[-1] for x in p]


def boundaries(edges, n, terminal):
    polynomials = [[0]*(len(edges)+1) for _ in range(2)]
    for word in product(range(2), repeat=n):
        energy = sum((word[i] ^ word[j]) != relation for i, j, relation in edges)
        polynomials[word[0] ^ word[terminal]][energy] += 1
    return [trim(p) for p in polynomials]


def shift_to_one(p):
    return [sum(a*comb(j, i) for j, a in enumerate(p) if j >= i) for i in range(len(p))]


def padded_sum(p,q,sign):
    return trim([(p[i] if i < len(p) else 0)+sign*(q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def controls():
    for length in range(2, 10):
        edges = [(i, i+1, int(i == 0)) for i in range(length)]
        left,right = boundaries(edges, length+1, length)
        a,b = boundaries(edges+[(length+1, length+2, 0)], length+3, length)
        divisor = gcd(a,b)
        assert divisor == [1,1]
        p,q = quotient(a,divisor)[0], quotient(b,divisor)[0]
        assert p == [2*x for x in left] and q == [2*x for x in right]
        assert gcd(p,q) == [1]
        numerator = shift_to_one(padded_sum(p,q,-1))
        assert numerator[:length] == [0]*length and numerator[length] != 0
        assert shift_to_one(padded_sum(p,q,1))[0] > 0
    for width in (0.4, 0.9, 2.5, 5.25):
        target = 0.7
        a = width/8
        t = exp(-target/a)
        b = 1-t/exp(1)
        rho = (1-t)/b
        r = (1+rho)/2
        assert abs(-a*log(1-b*rho)-target) < 1e-8
        assert 0 < rho < r < 1 and (rho/r <= 1-0.3*t)
    print('Eight exact boundary gcd removals and vanishing orders; four analytic-map controls.')


if __name__ == '__main__':
    controls()
