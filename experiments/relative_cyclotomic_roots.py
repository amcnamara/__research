"""Relative quadratic signs, exact Ramanujan moments and projected monomial slopes."""
from cmath import exp, pi
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from random import Random


def legendre(a,p):
    return 0 if a % p == 0 else (1 if pow(a,(p-1)//2,p) == 1 else -1)


def ram(k, primes):
    return prod(p-1 if k % p == 0 else -1 for p in primes)


def clean(s):
    return {key:val for key,val in s.items() if val}


def add(f,g):
    s = Counter(f)
    s.update(g)
    return clean(s)


def mul(f,g,L):
    acc = Counter()
    for (a,b),v in f.items():
        for (j,k),w in g.items():
            acc[(a+j)%L,(b+k)%L] += v*w
    return clean(acc)


def scale(f,v):
    return clean({k:v*w for k,w in f.items()})


def compile_formula(primes,clauses):
    L = prod(primes)
    chars = []
    for p in primes:
        step = L//p
        chars.append({(step*a,step*b): Fraction(legendre(-a*b,p),p)
                      for a in range(1,p) for b in range(1,p)})
    f = {}
    for clause in clauses:
        term = {(0,0):Fraction(1)}
        for j,sign in clause:
            half = scale(add({(0,0):1},scale(chars[j],sign)),Fraction(1,2))
            term = mul(term,half,L)
        f = add(f,term)
    return f


def trace(f,primes):
    return sum(c*ram(i,primes)*ram(j,primes) for (i,j),c in f.items())


def diag_zero(f,u,primes):
    # Mean-square norm at one primitive root and its rational conjugates.
    L = prod(primes)
    h = Counter()
    for (i,j),v in f.items():
        h[(i+u*j)%L] += v
    return sum(a*b*ram(k-l,primes) for k,a in h.items() for l,b in h.items()) == 0


def main():
    rng = Random(1947)
    primes = (3,5)
    L = prod(primes)
    units = [x for x in range(L) if gcd(x,L)==1]
    roots = [exp(2j*pi*x/L) for x in range(L)]
    tests = 0
    for _ in range(18):
        clauses = [[(rng.randrange(2),rng.choice((-1,1))) for _ in range(rng.randrange(1,3))]
                   for _ in range(rng.randrange(1,5))]
        f = compile_formula(primes,clauses)
        values = []
        for t,s in product(units, repeat=2):
            signs = [legendre(t*s,p) for p in primes]
            expected = sum(all(signs[j] == sign for j,sign in row) for row in clauses)
            value = sum(v*roots[(i*t+j*s)%L] for (i,j),v in f.items())
            assert abs(value-expected) < 1e-8
            if t == 1:
                assert diag_zero(f,s,primes) == (expected==0)
            values.append(expected)
            tests += 1
        assert trace(f,primes) == sum(values)
        assert trace(mul(f,f,L),primes) == sum(x*x for x in values)
    slopes = 0
    for p in (3,5,7,11,13):
        zs = [exp(2j*pi*x/p) for x in range(p)]
        sums = [(sum(zs[e*t%p] for t in range(1,p)),
                 sum(legendre(t,p)*zs[e*t%p] for t in range(1,p))) for e in range(p)]
        for a,b in product(range(p), repeat=2):
            x,y = sums[a]
            w,h = sums[b]
            actual = (y*h)/(x*w)
            expected = p*legendre(-a*b,p)
            assert abs(actual-expected) < 1e-7
            slopes += 1
    pairs = 0
    for n in range(3,13):
        counts = [Counter(),Counter()]
        for word in product(range(2),repeat=n):
            base = [word[i]^word[(i+1)%n] for i in range(n)]
            counts[0][sum(base)] += 1
            base[0] ^= 1
            counts[1][sum(base)] += 1
        assert counts[0][0] == 2 and counts[1][0] == 0
        for k in range(n+1):
            moments = [sum(c*x**k for x,c in row.items()) for row in counts]
            assert (moments[0] == moments[1]) == (k<n)
            pairs += 1
    print(f"{tests} primitive pair evaluations, two exact trace moments per formula, "
          f"{slopes} projected monomial slopes and {pairs} sharp parity-cycle moment comparisons")


if __name__ == "__main__":
    main()
