"""Singleton truth without accessible hidden binary equations.

The generator chooses a planted word to test the visibility boundary. The
actual decision procedures see no coordinates from the planted system.
"""
from random import Random
from itertools import combinations

from affine_switches_in_a_public_monomial_order import mix
from closed_public_products_below_the_last_degree import search
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire,bits,decide,evaluate,indexbits,kernel,polar_space,preserving,
    product_term,read,saturated,trace_kernel,units,wedge_masks)
from testing_public_signed_triples_without_a_complete_border import encode


def initial():
    rng = Random(0)
    terms = units(12)+wedge_masks(12)
    return [{x for x in terms if rng.randrange(2)} for _ in range(14)]


def combine(m):
    equations = [{x<<(12*j) for x in f} for j in range(m) for f in initial()]
    edges = [(1<<(12*i))|(1<<(12*j)) for i,j in combinations(range(m),2)]
    equations.extend({edges[0],x} for x in edges[1:])
    return equations


def change(n,eqs):
    axes = mix(n,Random(145))
    def sub(f):
        g = set()
        for x in f:
            h = {0}
            for i in indexbits(x):
                k = set()
                for y in indexbits(axes[i]):
                    k ^= product_term(h,(1<<(y-1) if y else 0))
                h = k
            g ^= h
        return g
    return [sub(f) for f in eqs]


def audit():
    eqs = initial()
    assert [v for v in range(4096) if all(not evaluate(f,v) for f in eqs)]==[0]
    assert len(polar_space(12,[{x for x in f if not x&1} for f in eqs]))==14
    partials = [sum(x^a for x in f if x.bit_count()==2 and x&a)
                for a in units(12)[1:] for f in eqs]
    assert not kernel(12,partials)
    for m in (1,3,4):
        n = 12*m
        rows = combine(m)
        if m<=3:
            rows = change(n,rows)
        low = saturated(n,rows)
        S = polar_space(n,low)
        assert len(low)==len(S)==len(rows)
        A = preserving(n,S)
        assert A==[units(n)]
        assert trace_kernel(n,A)==([],1)
        assert search(n,2,rows)[1]["closed"]==[]
        assert decide(n,rows)[0]=="outside"
        print("blocks, names, rank, operators, trace kernel",m,n,len(low),len(A),0)
        if m==1:
            for sign in (0,1):
                clauses,_ = encode(12,rows,sign,315+sign)
                dim,received,lift,gates,free = acquire(clauses)
                assert dim==12 and free==0
                answers = [lift(x) for x in range(4096)
                           if all(not evaluate(f,x) for f in received)]
                assert len(answers)==1
                assert all(any(answers[0][abs(x)]==int(x>0) for x in c) for c in clauses)
                assert read(clauses)[0]=="outside"
                print("signed, gates, words, rows",sign,gates,len(answers),len(clauses))


if __name__=="__main__":
    audit()
