"""Exact control for the width and both actions after a dense affine change."""

from random import Random
from acquiring_a_partial_multiplication_space_from_signed_triples import acquire,solve
from closed_public_products_below_the_last_degree import search
from testing_public_signed_triples_without_a_complete_border import (
    encode,evaluate,indexbits,invariant,operators,product_term,right,wedge)


def cells(k):
    for b in range(0,5*k,5):
        for f in wedge():
            yield {x<<b for x in f}
        for x in (9,20):
            c = {1<<(j+b) for j in indexbits(x)}
            for a in range(5*k):
                if not b<=a<b+5:
                    yield product_term(c,1<<a)


def affine(k):
    n = 5*k
    rng = Random(k+910)
    a = [(2<<i)|rng.randrange(2) for i in range(n)]
    for _ in range(15*n):
        i,j = rng.sample(range(n),2)
        a[i] ^= a[j]
    forms = [{0 if not j else 1<<(j-1) for j in indexbits(x)} for x in a]
    def base(z):
        return sum(evaluate(f,z)<<j for j,f in enumerate(forms))
    def substitute(f):
        terms = set()
        for x in f:
            g = {0}
            for j in indexbits(x):
                h = set()
                for t in forms[j]:
                    h ^= product_term(g,t)
                g = h
            terms ^= g
        return terms
    return base,list(map(substitute,cells(k)))


def check(k):
    n = 5*k
    base,eqs = affine(k)
    W,M = invariant(*operators(n,2,eqs))
    actual,report = search(n,2,eqs)
    assert len(W)==2*k
    assert report['basis']==1+n+3*k*(3*k-1)//2
    assert set(map(base,actual))=={1<<(5*i) for i in range(k)}
    assert set(map(base,right(W,M)))=={6<<(5*i) for i in range(k)}
    span = {0}
    for poly in report['closed']:
        row = sum(poly)
        span |= {x^row for x in span}
    distance = min(x.bit_count() for x in span if x)
    print("k, basis, dimension, left, minimum linear support",
          k,report['basis'],len(W),len(actual),distance)
    if k<=3:
        from reading_switch_witnesses_at_the_actual_public_address_rows import (
            antecedents, recover)
        rows,_ = encode(n,eqs,k%2,220+k)
        n1,received,_,gates,_ = acquire(rows)
        A,N = invariant(*operators(n1,2,received))
        assert n==n1 and len(A)==2*k
        assert all(any(evaluate(f,v) for f in received) for v in right(A,N))
        answers,_ = solve(rows)
        assert len(answers)==k
        print("signed, names, gates, checked",len(rows),len(answers[0]),gates,len(answers))
        assert recover(rows)[0]=="outside"
        antecedents(rows)


if __name__=="__main__":
    for k in (2,3,4,6,8):
        check(k)
