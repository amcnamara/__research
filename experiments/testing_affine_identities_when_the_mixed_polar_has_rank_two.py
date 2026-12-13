"""Strict comparisons on mixed binary bases with one extra quadratic.

The signed reader receives no test chart, role, exceptional index or word.
Exhaustive truth checks, including the overcomplete rows, are small controls.
"""

from collections import Counter
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from checking_the_mixed_pfaffian_filter_on_signed_rows import (
    mixed,pfaffian,unknown)
from closed_public_products_below_the_last_degree import insert
from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    pullback,saturated)
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    decide,polar_space,preserving,trace_kernel)
from recovering_a_binary_base_by_contracting_affine_identities import (
    acquire,attempt,read,separate,units)
from testing_one_omitted_quadratic_on_a_signed_public_pair import words
from testing_public_signed_triples_without_a_complete_border import encode,polar


def rank(points):
    span = {}
    for x in points:
        insert(span,1+(x<<1))
    return len(span)


def bipartite(k):
    return [{(1<<i)|(1<<(k+j))} for i in range(k) for j in range(k)]


def small():
    T = bipartite(2)
    good = set(words(4,T))
    totals = Counter()
    for mask in range(32):
        q = {3,12}^{x for i,x in enumerate([0]+units(4)) if mask>>i&1}
        F = mixed(T,q)
        assert not pfaffian(4,F)
        W = set(words(4,F))
        assert unknown(4,F)[0] in W
        ok = decide(4,F)[0]=="verified"
        assert ok==(mask!=31)
        B,G,_ = separate(4,F)
        assert len(G)==int(rank(good-W)==5)
        if G:
            assert set(words(4,B))==good
        totals[len(W),len(G)] += 1
    print("K22 (true, recovered codimension)",sorted(totals.items()))


def family(k):
    T = bipartite(k)
    # Change the row basis without changing the binary equations it spans.
    T = [f^T[0] if i//k!=i%k else f for i,f in enumerate(T)]
    q = {0,3,4,3<<k,4<<k}
    assert polar(q)==4 and polar(q^{1|(2<<k),2|(1<<k)})==2
    F = mixed(T,q)
    assert min(map(polar,F))>=4
    return F


def dense(n,F):
    # Involution I+J in even dimension.
    assert not n%2
    return [pullback(n,f,lambda x:x^(((1<<n)-1) if x.bit_count()&1 else 0))
            for f in F]


def equality(k):
    n = 2*k
    F = family(k)
    R = saturated(n,F)
    assert len(R)==k*k+5 and not pfaffian(n,F)
    A = preserving(n,polar_space(n,R))
    K,r = trace_kernel(n,A)
    assert sorted(K)==[7,7<<k] and r==6*(k-3)+5
    assert decide(n,F)[0]=="outside"
    for i in range(len(F)):
        assert len(saturated(n,F[:i]+F[i+1:]))==len(R)
    omit = unknown(n,F)
    assert omit[0] is None
    W = words(n,F)
    rejected = set(words(n,bipartite(k)))-set(W)
    assert rank(rejected)==n+1 and len(W)==1<<k
    w,stats,_ = attempt(n,F)
    assert w in W and stats[1:]==(k*k,1)
    print("side, full rank, omitted failures, solutions, statistics",
          k,len(R),len(F),len(W),stats)
    # Repetitions and zero rows do not change the solution criterion.
    G = F+[set(),F[-1],F[2]^F[3]]
    assert attempt(n,G)[0] in W and len(separate(n,G)[1])==1


def linear_chart(n,rows,seed):
    L = mix(n,Random(seed))
    def lift(z):
        return sum(((((h>>1)&z).bit_count()^h)&1)<<i for i,h in enumerate(L))
    return [pullback(n,f,lift) for f in rows]


def printed_equality(k,sign,seed,tiny=None):
    n = 2*k
    F = dense(n,family(k))
    rows,mark = encode(n,F,sign,seed,preserve=True)
    dim,E,expand,gates,free = acquire(rows)
    assert n==dim and not free and not pfaffian(n,E)
    assert len(E)==k*k+1 and min(map(polar,E))>=4
    assert decide(n,E)[0]=="outside"
    assert unknown(n,E)[0] is None
    word,stats,trace = read(rows)
    assert word and word[mark]==sign and stats[1:]==(k*k,1)
    print("signed, side, sign, seed, clauses, mark, gates, statistics",
          k,sign,seed,len(rows),mark,gates,stats)
    if tiny is not None:
        from reading_switch_witnesses_at_the_actual_public_address_rows import (
            Field,Selector,probe,short_print)
        probe(Field(1<<38),Selector(word,rows,sign))
        short_print(tiny,sign,word[mark])


def paths(k,negative):
    T = []
    for i in range(k):
        a,b,c = [1<<(3*i+j) for j in range(3)]
        T += [{a,a|b},{b,b|c} if negative else {c,b|c}]
    q = {0,1,5}
    return T,q


def path_tests():
    for k in (2,4):
        for negative in (False,True):
            n = 3*k
            T,q = paths(k,negative)
            F = mixed(T,q)
            X = set(words(n,T))
            Y = set(words(n,F))
            assert len(Y)==(0 if negative else 5**(k-1))
            assert rank(X-Y)==n+1 and not pfaffian(n,F)
            for seed in range(100):
                G = linear_chart(n,F,seed)
                if min(sum(z.bit_count()==2 for z in f) for f in G)<4:
                    continue
                triples,_ = encode(n,G,negative,seed,preserve=True)
                data = acquire(triples)
                if data is not None and data[0]==n and not data[-1]:
                    break
            else:
                raise AssertionError("no complete print")
            dim,E,_,_,_ = data
            assert not pfaffian(n,E)
            word,stats,trace = read(triples)
            assert bool(word)==bool(Y) and stats[1:]==(2*k,1)
            if negative:
                assert trace==[("zero",n)]
            print("paths, negative, clauses, hits",k,negative,len(triples),len(Y))


def through_two():
    # Joint (1,1) spans. Each of (0,1) and (1,0) separately need not span,
    # but together their affine hull is the entire space.
    T,q = paths(2,False)
    n = 12
    B = T+[{x<<6 for x in f} for f in T]
    g = {x<<6 for x in q}
    F = [f^(g if i&1 else q) for i,f in enumerate(B)]
    F += [q^B[0]^B[2],g^B[1]^B[3]]
    F = linear_chart(n,F,71)
    assert not pfaffian(n,F)
    hits = words(n,F)
    z,stats,_ = attempt(n,F,2)
    assert z in hits and len(hits)==25 and stats[1:]==(8,2)
    assert attempt(n,F,1)[0] is None
    print("two conditions, hits, statistics",len(hits),stats)


def comparison():
    from separating_a_public_filter_by_cubic_pfaffian_consequences import (
        five, masks, printed, recover)
    for neg in (False,True):
        rows = printed(5,five(neg),0)
        w,m = recover(rows)
        y,stats,trace = read(rows)
        assert m==31 and bool(w)!=neg
        assert y is None and stats==((8,4,1) if neg else (13,5,0))
        print("cubic comparison",len(rows),stats,m,bool(w))
    assert not masks(8,family(4))


if __name__=="__main__":
    from reading_switch_witnesses_at_the_actual_public_address_rows import packet
    small()
    comparison()
    path_tests()
    through_two()
    for k in (4,6,8):
        equality(k)
    tiny = packet()
    for k,seeds in ((4,(5,0)),(6,(4,5)),(8,(3,16))):
        for sign,seed in enumerate(seeds):
            printed_equality(k,sign,seed,tiny if k==4 else None)
