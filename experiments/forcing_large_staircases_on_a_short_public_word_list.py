"""Test one public ordering with exponentially many terms before extension."""

from itertools import combinations
from math import comb

from closed_public_products_below_the_last_degree import evaluate,indexbits
from extending_the_low_evaluations_of_a_mixed_public_filter import (
    saturated, solve)
from hidden_binary_literals_in_a_public_quadratic_span import product
from reading_all_public_words_with_exclusive_trigger_blocks import (
    clusters, true_count)
from surviving_public_selector_monomials import avoid, macaulay
from testing_public_signed_triples_without_a_complete_border import polar


def size(s):
    return sum(comb(1<<(s//j),j) for j in range(1,s+1))


def projection(s):
    blocks = [I for j in range(1,s+1)
              for I in combinations(range(1<<(s//j)),j)]
    assert len(blocks)==size(s)
    h = s*len(blocks)
    m = 1<<s
    # In the first m blocks, the first site is the pivot. Number the
    # remaining sites after the visible sums. Old coordinates come last.
    positions = [s*i for i in range(m)]
    chosen = set(positions)
    positions += [i for i in range(h) if i not in chosen]
    bits = [0]*h
    for j,i in enumerate(positions):
        bits[i] = 1<<j
    for b,I in enumerate(blocks):
        if len(I)>1:
            for site,i in enumerate(I):
                bits[s*i] ^= bits[b*s+site]
    # Verify all projected row coefficients, not just a sample of old words.
    for i in range(m):
        value = 0
        for b,I in enumerate(blocks):
            if i in I:
                value ^= bits[b*s+I.index(i)]
        assert value==1<<i
    return [1<<(h+i) for i in range(8)]+bits


def pullback(F,chart):
    table = {0:{0}}
    for u in set().union(*F)-{0}:
        axes = [chart[j] for j in indexbits(u)]
        table[u] = product(axes[0],axes[-1])
    result = []
    for f in F:
        p = set()
        for t in f:
            p ^= table[t]
        result.append(p)
    return result


def first():
    s = 2
    k = size(s)
    n = 8+s*k
    F = pullback(clusters(s,k),projection(s))
    assert min(map(polar,F))>=8
    cap = true_count(s,k)
    for j in (2,3):
        rows = macaulay(n,saturated(n,F),j)
        old = avoid(n,rows,1<<n)
        prefix = (1<<(s//j)) if j<=s else 0
        assert set(range(1<<prefix))<=set(old)
        print("old",n,j,len(old),flush=True)
    A,log = solve(n,F,cap)
    assert len(A)==cap==76 and len(set(A))==cap
    assert all(not evaluate(f,z) for f in F for z in A)
    print("compressed",n,len(A),log,flush=True)


if __name__=="__main__":
    first()
    for s in (4,6,8,10,12):
        if s<=8:
            projection(s)
        k = size(s)
        print("s, blocks, n, count, old d2,d3 lower exponents",
              s,k,8+s*k,true_count(s,k),1<<(s//2),1<<(s//3))
