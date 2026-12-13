"""Blind degree-three recovery, even indecomposable classes and original probes."""

from itertools import combinations,product
from random import Random

from affine_switches_in_a_public_monomial_order import mix
from closed_public_products_below_the_last_degree import search
from hidden_binary_literals_in_a_public_quadratic_span import decide as simple
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import (
    acquire,bits,decide,evaluate,indexbits,product_term,read,saturated,units)
from testing_mixed_binary_products_on_the_public_torus import disguise,torus
from testing_public_signed_triples_without_a_complete_border import encode


def binary_system(n,pairs,seed,first=False):
    if first:
        # The known test orientation is measured at one forced variable.
        # Recovery uses the same solver with no designated variable.
        L = [3]+[((x&~1)<<1)|(x&1)|(2*((177+j)%3==1))
                 for j,x in enumerate(mix(n-1,Random(seed)))]
    else:
        L = mix(n,Random(seed))
    def forbidden(literal):
        alpha = L[abs(literal)-1]
        return set(bits(alpha>>1))^({0} if (alpha&1)^(literal>0) else set())
    out = []
    for a,b in pairs:
        row = set()
        for x in forbidden(a):
            row ^= product_term(forbidden(b),x)
        out.append(row)
    rng = Random(31+seed)
    if len(out)>=2:
        for i in range(4*len(out)):
            a,b = rng.sample(range(len(out)),2)
            out[a] ^= out[b]
    return out


def census():
    literals = [(a*s,b*t) for a,b in combinations(range(1,4),2)
                for s,t in product((1,-1),repeat=2)]
    counts = [0,0,0]
    def check(n,pairs,seed):
        eqs = binary_system(n,pairs,seed)
        status,x,_ = decide(n,eqs)
        words = [y for y in range(1<<n)
                 if all(not evaluate(f,y) for f in eqs)]
        assert status==("verified" if words else "impossible")
        assert not words or x in words
        counts[int(bool(words))] += 1
        counts[2] += len(words)
    for i in range(1<<len(literals)):
        check(3,[literals[k] for k in indexbits(i)],442+i)
    print("exhaustive NO, YES, words",counts)
    counts[:]=[0,0,0]
    rng = Random(917)
    for n in range(4,10):
        pool = [a*b for a in range(1,n+1) for b in (-1,1)]
        for j in range(90):
            check(n,[tuple(rng.choices(pool,k=2))
                     for _ in range(rng.randint(n//2,3*n))],j+100*n)
    print("repetitions NO, YES, words",counts)
    assert decide(4,[{0,3,12}])[0]=="outside"


def even():
    for n in (4,6,10):
        eqs = binary_system(n,[(-i,-j) for i,j in combinations(range(1,n+1),2)],117)
        status,_,log = decide(n,eqs)
        assert simple(n,eqs)[0]=="outside" and status=="verified"
        assert log[0][3:]==(n*n,0,n,1,n,n+1)
        print("clique",log[0])
    for k in (2,4,8):
        clauses = [(-i,-j) for i in range(1,k+1) for j in range(k+1,2*k+1)]
        eqs = binary_system(2*k,clauses,182)
        status,_,log = decide(2*k,eqs)
        assert log[0][3:]==(2*k*k,0,2*k,2,k,0)
        assert status=="verified" and simple(2*k,eqs)[0]=="outside"
        print("free twins",log[0])
    for positive in (0,1):
        eqs,_ = disguise(25,torus(5,positive),3711)
        status,_,log = decide(25,eqs)
        assert status==("verified" if positive else "impossible")
        print("torus",positive,status,log)


def attached(good):
    # The two directed triangles share their first site. At the positive
    # sign the last implication into 1 is reversed. Sites 6..10 form a
    # cycle of which site 8 has a clone.
    pairs = [(-1,2),(-2,3),(-3,-1),(1,4),(-4,5),(-5,-1 if good else 1),
             (-3,-6),(-6,-7),(-7,-8),(-8,-9),(-9,-10),(-10,-6),(-7,-11),(-11,-9)]
    return binary_system(11,pairs,971,True)


def original():
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field, Selector, antecedents, packet, probe, recover, short_print)
    tiny = packet()
    for sign,good in product((0,1),(True,False)):
        rows,held = encode(11,attached(good),sign,first_seed(sign))
        n,received,_,gates,_ = acquire(rows)
        assert n==11 and search(n,2,received)[1]["closed"]==[]
        assert simple(n,received)[0]=="outside"
        status,word,log = read(rows)
        assert status==("verified" if good else "impossible")
        print("source",sign,good,len(rows),gates,held,status,log)
        if good:
            assert word[held]==sign
            assert recover(rows)[0]=="outside"
            antecedents(rows)
            probe(Field(1<<38),Selector(word,rows,sign))
            short_print(tiny,sign,word[held])


def first_seed(sign):
    return 235+sign


if __name__=="__main__":
    census()
    even()
    original()
