"""Dimension and cross-loop error tests for tracial realizations."""
from fractions import Fraction
from itertools import product
from math import log2, pi, sin, sqrt


def entropy(weights):
    total = sum(weights)
    return -sum((w/total)*log2(w/total) for w in weights if w)


def entropy_tests():
    count = 0
    for weights in product(range(3), repeat=8):
        total = sum(weights)
        if not total:
            continue
        sum_cond = 0
        for i in range(3):
            pairs = [(weights[x],weights[x^(1<<i)]) for x in range(8) if x & (1<<i)==0]
            tv = sum(abs(a-b) for a,b in pairs)/total
            cond = sum((a+b)*entropy((a,b)) for a,b in pairs if a+b)/total
            assert cond+1e-12 >= 1-tv
            sum_cond += cond
        assert sum_cond <= entropy(weights)+1e-12
        count += 1
    return count


def permutation_transports():
    # H_j(x) = exp(2 pi i x_j/n); V_i shifts the whole grid by one vector.
    # The diagonal displacement is n/2, while an off-diagonal shift need not
    # give a central sign. Squared Hilbert-Schmidt norms are squared chords.
    checks = 0
    for n in (4,6,8,10):
        for shift in range(n):
            for angle in range(1,n):
                turns = (angle*shift)%n
                delta = min(turns,n-turns)
                measured = sum(((t<n) != ((t+2*turns)%(2*n)<n)) for t in range(2*n))
                change = Fraction(measured,2*n)
                assert change == Fraction(2*delta,n)
                chord = 2*sin(pi*delta/n)
                assert change <= chord/2 + 1e-12
                checks += 1
    return checks


def loads():
    controls = 0
    for b in range(1,100):
        for r in range(1,b+1):
            u = [b//r+(i<b%r) for i in range(r)]
            q = 2*r
            e = sum(v*(v-1) for v in u)
            assert sum(u)==b and e < Fraction(b*b,r)
            t = sqrt(q/e) if e>q else 1
            assert b <= q/t+t*e+1e-12
            if b > 2*q:
                assert e >= Fraction(b*b,4*q)
            controls += 1
    return controls


if __name__ == '__main__':
    print('Entropy distributions, random diameter comparisons, and balanced Pauli allocations:',
          entropy_tests(), permutation_transports(), loads())
