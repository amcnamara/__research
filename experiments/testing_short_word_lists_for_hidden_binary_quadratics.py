"""Truth-table audit of evaluation bases and filtering beyond one extra row."""

from math import comb
from random import Random
from itertools import product
from a_minimum_list_for_later_public_quadratic_conditions import (
    basis,conjunction,evaluate,filtered,read,units,withhold)
from checking_the_mixed_pfaffian_filter_on_signed_rows import (
    acquire,contradiction,good_rows,printed,split,unknown)
from closed_public_products_below_the_last_degree import insert
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import wedge_masks
from testing_one_omitted_quadratic_on_a_signed_public_pair import base,words
from testing_public_signed_triples_without_a_complete_border import encode
from testing_the_prescribed_classes_of_hidden_binary_products import binary_system


def check(n,F,d):
    actual = words(n,F)
    sample = basis(n,F,d)
    assert sample is not None
    seen = set()
    for x,g in sample:
        assert x in actual and evaluate(g,x)
        assert not any(evaluate(g,w) for w in seen)
        seen.add(x)
    span = {}
    support = [x for x in range(1<<n) if x.bit_count()<=d]
    for x in actual:
        insert(span,sum(((x&m)==m)<<j for j,m in enumerate(support)))
    assert len(sample)==len(seen)==len(span)
    return len(actual),len(span)


def groups():
    for k,d in ((3,0),(3,1),(3,2),(4,3),(5,2)):
        count,rank = check(2*k,base(k),d)
        assert rank==2*sum(comb(k,i) for i in range(d+1))-1
        print("K(k,k), k, degree, count, rank",k,d,count,rank)
    # All points are essential on d disjoint k-cliques.
    for k,d in ((5,1),(3,2),(2,3)):
        pairs = [(-i-1,-j-1) for i in range(d*k) for j in range(i) if i//k==j//k]
        count,rank = check(k*d,binary_system(k*d,pairs,777),d)
        assert rank==count==(k+1)**d
        print("cliques",k,d,count,rank)


def two():
    # A saved trial with two independent extras on eight compressed names.
    rng = Random(239)
    n = 8
    T = base(4)
    for _ in range(75):
        F = [{v for v in [0]+units(n)+wedge_masks(n) if rng.randrange(2)}
             for _ in range(2)]
    hits = words(n,T+F)
    assert len(hits)==8 and withhold(n,T+F,1)[0] is None
    assert words(n,T+[conjunction(F)])==hits
    z,idx,log = withhold(n,T+F,2)
    assert z==51 and idx==(16,17) and log[0][3]==2
    print("2 omissions",len(hits),z,idx,log)
    for seed in (0,1):
        rows,_ = encode(n,T+F,seed,seed,preserve=True)
        assert read(rows,1)[0] is None
        word,deleted,_ = read(rows,2)
        assert word is not None and len(deleted)==2
        assert all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
        print("signed 2 omissions",len(rows),deleted)


def regression():
    rng = Random(119)
    tests = hits = 0
    traces = set()
    for n in range(3,9):
        terms = [0]+units(n)+wedge_masks(n)
        pool = [x*y for x in range(1,n+1) for y in (1,-1)]
        for j in range(36):
            pairs = [tuple(rng.choices(pool,k=2)) for _ in range(rng.randint(1,n+4))]
            T = binary_system(n,pairs,202+j)
            F = [{v for v in terms if rng.randrange(2)} for _ in range(1+j%2)]
            truth = words(n,T+F)
            word,log = filtered(n,T,conjunction(F))
            assert (word in truth) if truth else word is None
            traces.update(x[0] for x in log)
            hits += bool(truth)
            tests += 1
    print("bounded random filters",tests,hits,sorted(traces))


def comparison():
    for n,rows,count in [(8,printed(8,good_rows(),s),18) for s in (0,1)] + [
            (6,printed(6,contradiction(),0),0)]:
        dim,R,expand,_,free = acquire(rows)
        assert dim==n and not free
        assert unknown(n,R)[0] is None
        T,q,mask = split(n,R)
        z,_ = filtered(n,T,q)
        assert len(words(n,R))==count
        assert (z is None)==(not count)
        if z is not None:
            w = expand(z)
            assert all(any(w[abs(i)]==int(i>0) for i in c) for c in rows)
        print("mixed acquisition",len(rows),mask,z,count)


if __name__=="__main__":
    groups()
    two()
    regression()
    comparison()
