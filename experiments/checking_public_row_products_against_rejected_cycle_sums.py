"""Public affine-support identities, including long odd sums and a failed case."""

from itertools import combinations
from random import Random

from separating_a_public_equation_by_affine_closure_of_its_support import (
    Probe,acquire,read,supports,units)
from testing_affine_identities_when_the_mixed_polar_has_rank_two import (
    attempt,decide,encode,linear_chart,mixed,paths,pfaffian,rank,unknown,words)
from testing_two_minors_on_mixed_public_equations import marked
from semilinear_shift_grouping import solver


def cycle(k,h):
    """Negative pairs allow a clique of the cycle or arbitrary extra bits."""
    if k<5:
        raise ValueError("need a triangle-free cycle")
    rim = {(1<<i)|(1<<((i+1)%k)) for i in range(k)}
    T = [{i|j} for i,j in combinations(units(k+h),2)
         if (i|j) not in rim and i<1<<k]
    F = [rim^set.union(*T) if len(T)%2==0 else rim]+[f^rim for f in T]
    return F,rim


def check_cycle(k,h):
    F,R = cycle(k,h)
    n = k+h
    P = Probe(n,F)
    mask = (1<<len(F))-1
    X = {0,*units(k),*range(0,1<<n,1<<k)}
    assert all(P.at(z)==0 for z in X)
    assert all(P.at(z)==mask for z in R)
    assert rank(R)==k-1+k%2 and not any(a^b^c in X for a in R for b in R for c in R)
    # The kernel of this cycle incidence consists of the empty and full rim.
    assert solver(list(R))[1]==[(1<<k)-1]
    assert (rank(R|{0})==rank(R))==bool(k%2)
    G = linear_chart(n,F,77)
    z,b,steps = Probe(n,G).solve(quick=False)
    assert b==(mask if k%2 else None)
    truth = words(n,G)
    assert len(truth)==len(X)
    assert z in truth if b else z is None
    assert not pfaffian(n,G)
    print("cycle, added, masks, steps, hits, base reader",
          k,h,b,steps,len(truth),decide(n,G)[0])


def multiple_erasures():
    for h in (2,3,6,12,24,48):
        F = marked(4,h)
        p = Probe(8+h,F)
        b = p.collisions()
        assert b==(1<<len(F))-1
        if h<=12:
            z,mask,count = p.solve()
            assert (z,mask,count)==(4,b,0)
        else:
            z = "mask only"
        print("added bits, rank of displayed list, support, word",
              h,len(F),b.bit_count(),z)


def compare(n,F):
    """Exhaust every actual polynomial combination for the smallest systems."""
    p = Probe(n,F)
    def affine(a):
        allowed = [x for x in range(1<<n) if (p.at(x)&a).bit_count()%2]
        if not allowed:
            return True
        return len(allowed)==1<<(rank(allowed)-1)
    valid = [a for a in range(1<<len(F)) if affine(a)]
    # Recover the same valid selectors by imposing every cubic identity.
    for a in range(1<<len(F)):
        live = [x for x in range(1<<n) if (p.at(x)&a).bit_count()%2]
        all_pass = all((d&a).bit_count()%2==0
                       for x,y in combinations(live,2) for d in p.polar(x^y))
        assert all_pass==(a in valid)
    for b in (p.collisions(),p.cubic()[0]):
        if b:
            assert all((b&a).bit_count()%2==0 for a in valid)
    return len(valid)


def census():
    rng = Random(831)
    masks = 0
    for n in range(2,6):
        terms = [t for layer in supports(n,2) for t in layer]
        for _ in range(10):
            F = [{t for t in terms if rng.randrange(2)} for _ in range(5)]
            masks += compare(n,F)
    print("affine support comparison",40,40*32,masks)


def two_answers():
    for neg in (False,True):
        for k in (2,4):
            n = 3*k
            T,q = paths(k,neg)
            F = linear_chart(n,mixed(T,q),71)
            p = Probe(n,F)
            z,b,steps = p.solve(False)
            assert b==(1<<len(F))-1
            trial = words(n,F)
            assert not trial if neg else z in trial
            assert (z is None)==neg
            print("paths, negative, index, candidate",k,neg,b,z)


def actual(tiny,sign):
    from reading_switch_witnesses_at_the_actual_public_address_rows import (
        Field, Selector, probe, short_print)
    rows,mark = encode(11,linear_chart(11,marked(4,3),11),sign,11,preserve=True)
    n,F,expand,_,free = acquire(rows)
    assert (n,len(rows),len(F),free)==(11,4604,41,0)
    assert decide(n,F)[0]=="outside" and unknown(n,F)[0] is None
    assert not pfaffian(n,F) and attempt(n,F)[0] is None
    hits = words(n,F)
    assert len(hits)==23 and not Probe(n,F).collisions()
    w,b,cost = read(rows)
    assert b==(1<<41)-1 and w[mark]==sign
    x, = [u for u in hits if expand(u)==w]
    print("signed, clauses, sign, steps, primary, mark",len(rows),sign,cost,x,mark)
    probe(Field(1<<38),Selector(w,rows,sign))
    short_print(tiny,sign,w[mark])


def product_boundary():
    from receiving_every_projected_mask_on_the_signed_clauses import (
        products,hits,masks)
    for sign in (0,1):
        rows,_ = encode(8,linear_chart(8,products(),sign),sign,sign,preserve=True)
        n,F,expand,_,_ = acquire(rows)
        w,b,steps = Probe(n,F).solve()
        assert w is None and b is None
        C,_ = masks(n,F,2)
        valid = list(hits(n,F,C))
        assert len(C)==5 and valid==[(31,(2,25)[sign])]
        z = expand(valid[0][1])
        assert all(any(z[abs(l)]==int(l>0) for l in c) for c in rows)
        print("product comparison",len(rows),steps,C,valid)


if __name__=="__main__":
    from reading_switch_witnesses_at_the_actual_public_address_rows import packet
    census()
    for k,h in ((5,0),(5,1),(6,0),(7,0),(5,2),(7,1)):
        check_cycle(k,h)
    multiple_erasures()
    two_answers()
    tiny = packet()
    for sign in (0,1):
        actual(tiny,sign)
    product_boundary()
