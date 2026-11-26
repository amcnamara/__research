"""Fiber-averaged Fourier atoms, exact one-site costs, and prefix search."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from relative_cyclotomic_roots import compile_formula, legendre


def atoms(f,primes):
    # A common CRT factor rescales both root exponents; its quadratic sign squares away.
    terms = []
    for (a,b),v in f.items():
        for p in primes:
            v *= (1 if a%p==0 else Q(-1,p-1))*(1 if b%p==0 else Q(-1,p-1))
        terms.append((v,tuple(p*legendre(-a*b,p) for p in primes)))
    return terms


def search(values,primes):
    n = len(primes)
    out = {}
    def walk(prefix,weights):
        k = len(prefix)
        sq = sum(v*w*prod(1+a*b for a,b in zip(r[k:],t[k:]))
                 for v,r in weights for w,t in weights)
        if not sq:
            return
        assert sq > 0
        if k == n:
            out[prefix] = sum(v for v,r in weights)
            return
        walk(prefix+(0,),weights)
        walk(prefix+(1,),[(v*r[k],r) for v,r in weights])
    walk((),values)
    return out


def local_cost(p,u,v):
    return abs(v)*Q((p-1)**2,p) + max(0,abs(u)-abs(v)/p)


def main():
    rng = Random(1207)
    costs = folds = 0
    for p in (3,5,7,11,13):
        for u,v in product(range(-4,5),repeat=2):
            u,v = Q(u),Q(v)
            extremum = max(s*u*x + t*v*Q((p-1)**2-x,p)
                           for x in (0,1) for s,t in product((-1,1),repeat=2))
            assert extremum == local_cost(p,u,v)
            costs += 1
        assert local_cost(p,Q(1,2),Q(1,2)) == Q(p-1,2)
    for k in range(1,9):
        for bits in product((0,1),repeat=k):
            signs = [1-2*x for x in bits]
            running = 1
            sos = 0
            for x in signs:
                sos += 2*(((1-running)//2)*((1-x)//2))**2
                running *= x
            assert sum(bits)-(1-running)//2 == sos
            folds += 1
    primes = (3,5)
    for _ in range(10):
        clauses = [[(rng.randrange(2),rng.choice((-1,1))) for _ in range(rng.randrange(1,3))]
                   for _ in range(4)]
        f = compile_formula(primes,clauses)
        terms = atoms(f,primes)
        got = search(terms,primes)
        for x in product((-1,1),repeat=2):
            expected = sum(all(x[i]==s for i,s in c) for c in clauses)
            assert expected == sum(w*prod(a**b for a,b in zip(x,bits)) for bits,w in got.items())
    print(f"{costs} exact local norm dualities, {folds} telescoping SOS rows, "
          "10 hidden Fourier-support extractions with all input sign words checked")


if __name__ == "__main__":
    main()
