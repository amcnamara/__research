"""Prime support profiles and majority rounding for signed projection sections."""

from fractions import Fraction
from itertools import product
from math import gcd
from random import Random


def patterns(entries):
    factors = [abs(x) for x in entries if abs(x) > 1]
    while True:
        pair = next(((i,j) for i,a in enumerate(factors) for j in range(i)
                     if factors[j] != a and gcd(a, factors[j]) > 1), None)
        if pair is None:
            break
        i,j = pair
        a,b = factors.pop(i), factors.pop(j)
        d = gcd(a,b)
        factors.extend(x for x in (d,d,a//d,b//d) if x>1)
    assert all(a == b or gcd(a,b) == 1 for a in factors for b in factors)
    return {tuple(x == 0 for x in entries)} | {
        tuple(x % f == 0 for x in entries) for f in factors}


def correlations(weights):
    pivot = next(i for i,w in enumerate(weights) if w)
    labels = len(weights)
    sums = [0]*labels
    for spins in product((-1,1), repeat=labels):
        val = sum(w*x for w,x in zip(weights,spins))
        sign = 1 if val>0 else -1 if val<0 else spins[pivot]
        sums = [s + sign*x for s,x in zip(sums,spins)]
    return [Fraction(s,2**labels) for s in sums]


def check_profiles():
    rng = Random(642)
    primes = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
    for _ in range(96):
        entries = [rng.randint(-48,48) for _ in range(15)]
        exact = {tuple(x%p==0 for x in entries) for p in primes}
        assert patterns(entries) == exact
    assert len(patterns([0, 6**39, 6**11, 35**9, 6**8*35**13])) == 3
    return 97


def check_sections():
    mapping = (0,0,1,1,2,2)
    count = 0
    for B in product((-1,0,1,2), repeat=6):
        if sum(B)!=1:
            continue
        A = [sum(B[j] for j in range(6) if mapping[j]==i) for i in range(3)]
        for p in (0,2,3,5):
            norm = abs if p==0 else lambda x: int(x % p != 0)
            weights = list(map(norm,A))
            c = correlations(weights)
            assert min(c)>=0
            true_score = sum(norm(x)*c[mapping[j]] for j,x in enumerate(B))
            lower = sum(w*r for w,r in zip(weights,c))
            assert true_score >= lower
            count += 1
    for K in (2,3,4):
        mass = [0,0] + [1]*(2*K+1)
        c = correlations(mass)
        assert c[:2] == [0,0] and min(c[2:]) == max(c)
        assert max(c) == Fraction(sum(abs(sum(x)) for x in product((-1,1),repeat=2*K+1)),
                                  (2*K+1)*2**(2*K+1))
    return count


if __name__ == '__main__':
    print(f"{check_profiles()} common-prime support spectra and {check_sections()} signed "
          "majority bounds passed, including three diffuse integral controls.")
