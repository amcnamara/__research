"""Check the combined parser, exceptional-row separation and actual filter."""

from itertools import combinations
from random import Random

from filtering_a_hidden_binary_system_by_one_more_quadratic import (
    acquire, evaluate, filtered, unknown)
from hidden_binary_literals_in_a_public_quadratic_span import product
from pinning_maximal_classes_of_affinely_hidden_binary_clauses import units
from separating_one_mixed_quadratic_by_polar_minors import (
    indexbits, multiply, pfaffian, split)
from reading_switch_witnesses_at_the_actual_public_address_rows import Field, Selector, probe
from testing_public_signed_triples_without_a_complete_border import prohibited
from testing_the_prescribed_classes_of_hidden_binary_products import binary_system


def mixed(T,q):
    """For even length the new list is an invertible output mixing."""
    if len(T)%2:
        raise ValueError("need an even base here")
    total = set(q)
    for f in T:
        total ^= f
    return [total]+[q^f for f in T]


def printed(n,eqs,seed):
    """Share the AND gates. Each output keeps its own XOR chain."""
    rng = Random(seed)
    rows = list(prohibited([1,2,3],any))
    largest = 3+n
    names = {x:3+x.bit_length() for x in units(n)}
    for z in sorted(set().union(*eqs)):
        if z.bit_count()==2:
            i,j = [4+h for h in indexbits(z)]
            largest += 1
            names[z] = largest
            rows.extend([(largest,-i,-j),(-largest,i,1),(-largest,j,1)])
    for f in eqs:
        terms = [names[x] for x in sorted(f-{0})]
        if len(terms)<3:
            raise ValueError("fixture requires at least three nonconstant terms")
        rng.shuffle(terms)
        while len(terms)>3:
            largest += 1
            triple = (terms.pop(),terms.pop(),largest)
            rows.extend(prohibited(triple,lambda b:sum(b)%2))
            terms.append(largest)
        rows.extend(prohibited(terms,lambda b:sum(b)%2!=(0 in f)))
    ids = list(range(1,largest+1))
    rng.shuffle(ids)
    tags = {i:y*rng.choice((-1,1)) for i,y in enumerate(ids,1)}
    raw = [tuple(rng.sample([tags[abs(i)]*(1 if i>0 else -1) for i in c],3))
           for c in rows]
    rng.shuffle(raw)
    return raw


def product_test():
    for m in range(1,7):
        for a in range(1<<m):
            for b in range(1<<m):
                f = product(a,b)
                y = sum(1<<i for i in range(m) if 1<<i in f)
                for i,j in combinations(range(m),2):
                    if (1<<i)|(1<<j) in f:
                        y |= 1<<(m+j*(j-1)//2+i)
                assert multiply(a,b,m)==y


def good_rows():
    t = binary_system(8,[(-i,-j) for i in range(1,5) for j in range(5,9)],37)
    return mixed(t,{3,12})


def literal(rows,allow_omission=False):
    n,eqs,expand,_,free = acquire(rows)
    assert not free
    base,q,mask = split(n,eqs)
    assert mask==(1<<len(eqs))-1
    z,log = filtered(n,base,q)
    possible = [i for i in range(1<<n) if all(not evaluate(f,i) for f in eqs)]
    omitted = unknown(n,eqs)[0]
    assert (omitted is not None)==allow_omission
    print("rows, inputs, equations, mask, omitted, split, exact solutions",
          len(rows),n,len(eqs),mask,omitted,z,len(possible),flush=True)
    if z is None:
        assert not possible
        return None
    assert z in possible
    word = expand(z)
    assert all(any(word[abs(i)]==int(i>0) for i in c) for c in rows)
    return word


def contradiction(seed=0):
    base = binary_system(6,[(-3,2),(-2,1),(-6,5),(-5,4)],seed)
    q = {0}
    for edge in [(-3,1),(-6,4)]:
        q ^= binary_system(6,[edge],seed)[0]
    return mixed(base,q)


def small():
    rows = good_rows()
    assert unknown(8,rows)[0] is None
    base,q,mask = split(8,rows)
    word,_ = filtered(8,base,q)
    assert word==81 and mask==131071
    print("combined witness, mask",word,mask)
    # The triangle has no independent four-set. The only base edge on
    # 1,2,4,5 is 1,2, and the missing 4,5 pair kills its mixed coefficient.
    assert pfaffian(5,[{3},{5},{6},{9,18}])==[8]
    # Both a matching of rank four and a pure affine row can be missed.
    cross = [{5},{6},{9},{10}]
    assert not pfaffian(4,cross+[{3,12}])
    assert not pfaffian(4,cross+[{1}])
    assert product(9,6)=={3,5,10,12}


if __name__=="__main__":
    product_test()
    small()
    field = Field(1<<38)
    for seed in range(6):
        rows = printed(8,good_rows(),seed)
        word = literal(rows,seed in (2,5))
        assert len(rows)==1091 and word
        if seed<2:
            probe(field,Selector(word,rows,seed))
    assert literal(printed(6,contradiction(),0)) is None
