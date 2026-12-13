"""A nonzero idempotent in the trace kernel survives every affine chart.

The eight old coordinates are used only to construct and check the example.
The public reader below receives shuffled signed triples.
"""

from itertools import combinations

from closed_public_products_below_the_last_degree import search
from growing_product_conditions_with_a_hidden_free_choice import (
    encode,family,linear_chart,mixed,products,signed)
from reading_switch_witnesses_at_the_actual_public_address_rows import Field, Selector, probe
from receiving_every_projected_mask_on_the_signed_clauses import words
from recovering_public_patterns_for_hidden_trigger_products import (
    acquire,apply,basis,kernel,pack,polar_space,preserving,read,times,transpose,units,unpack)
from testing_public_signed_triples_without_a_complete_border import polar


def evaluations(n,F):
    truth = words(n,F)
    terms = [0]+units(n)
    full = terms+[x|y for x,y in combinations(units(n),2)]
    ranks = []
    for cols in (terms,full):
        rows = (sum(((x&t)==t)<<i for i,t in enumerate(cols)) for x in truth)
        ranks.append(len(basis(rows)))
    assert ranks==[n+1,len(full)-len(F)]
    return len(truth),ranks


def check_trace(n,F,*,old=False):
    S = polar_space(n,F)
    assert len(S)==len(F)
    A = preserving(n,S)
    C = [pack(n,M) for M in A]
    D = [pack(n,transpose(n,M)) for M in A]
    R = kernel(len(A),[sum(((u&v).bit_count()%2)<<i for i,u in enumerate(C)) for v in D])
    assert len(R)==6  # The six-bit enumeration only checks this test family.
    V = [apply(C,x) for x in R]
    projectors = []
    for j in range(1,64):
        X = unpack(n,apply(V,j))
        if times(X,X)==X:
            projectors.append(X)
    assert sorted(len(basis(X)) for X in projectors)==[2]*8+[4]*16
    if old:
        assert [0,2,0,0,0,0,0,128] in projectors
    return len(A),len(R),len(projectors)


def high_rows(h):
    """Every mixed row includes q and has polar rank at least 4+2h."""
    assert h>=2 and not h%2
    F = family(h,pairs=h)
    q = set()
    for f in F:
        q ^= f
    T = [f^q for f in F[1:]]
    R = {3<<(2*i) for i in range(4+h)}
    new = mixed([R]+[f^R for f in T[1:]],q)
    assert min(map(polar,new))>=4+2*h
    return new


def first_pair(rows,sign):
    """Return an indexed first address. Add the public shift for the mate."""
    rows = tuple(map(tuple,rows))
    if sign not in (0,1) or any(len(row)!=3 or 0 in row or len(set(map(abs,row)))!=3
                              for row in rows):
        return None
    word,_ = read(rows)
    if word is None:
        return None
    return Selector(word,rows,sign)


def run():
    print("old ranks and trace test",evaluations(8,products()),check_trace(8,products(),old=True))
    field = Field(1<<38)
    for h,seeds in ((2,[0,2]),(3,[41,3]),(4,[34,93])):
        for sign,seed in enumerate(seeds):
            rows,_ = signed(h,seed,sign)
            n,F,_,_,_ = acquire(rows)
            assert search(n,2,F)[1]["closed"]==[]
            print("signed",len(rows),evaluations(n,F),check_trace(n,F))
    for h in (2,4,6):
        n = 8+3*h
        for sign in (0,1):
            seed = 482*h+sign
            F = linear_chart(n,high_rows(h),seed)
            rows,_ = encode(n,F,sign,seed,preserve=True)
            d,G,_,_,free = acquire(rows)
            assert n==d and len(F)==len(G) and not free
            low = min(map(polar,G))
            assert low>=4+2*h
            trace = check_trace(n,G)
            assert trace[0]==10+4*h+h*h
            s = first_pair(rows,sign)
            assert s is not None
            print("growing signed",n,sign,len(rows),low,trace,s.labels,s.Q)
            probe(field,s)


if __name__=="__main__":
    run()
