"""Compare coefficient-space degree four with intersections of truth tables."""
from collections import Counter
from itertools import product
from random import Random

from reading_a_quadratic_test_on_mixed_one_guard_equations import (
    add,basis,bits,choose,coefficient_mask,indexbits,product_basis,
    product_finder,propose,solve,terms,units,values)
from repairing_private_pairs_on_a_common_quadratic_space import mixed


def subsets(items):
    return [{items[j] for j in indexbits(t)} for t in range(1<<len(items))]


def truth(n,f):
    return sum((sum(x&t==t for t in f)%2)<<x for x in range(1<<n))


def flats(m):
    # List every affine coefficient section by adding one equation at a time.
    all_ones=(1<<(1<<m))-1
    tests=[(sum((((u&a).bit_count()&1)==b)<<u for u in range(1<<m)),(a,b))
           for a in range(1,1<<m) for b in (0,1)]
    seen={all_ones:[]}
    todo=[all_ones]
    while todo:
        x=todo.pop()
        for y,pin in tests:
            if x&y not in seen:
                seen[x&y]=seen[x]+[pin]
                todo.append(x&y)
    return list(seen.items())


def check(n,F,rng,sections,hit):
    G=mixed(n,F,rng.randrange(1<<20))
    m=len(G)
    affine=[truth(n,x) for x in subsets([0]+units(n))]
    plain={x&y for x in affine for y in affine}
    good=sum((truth(n,add(G,u)) in plain)<<u for u in range(1<<m))
    expected=len(basis(indexbits(good)))
    assert expected in (m-1,m)
    def check_pair(data):
        u,(a,b)=data
        assert good>>u&1
        assert truth(n,add(G,u))==truth(n,a)&truth(n,b)
        return u
    find=product_finder(n,G)
    for flat,section in sections:
        data=find(section)
        assert bool(data)==bool(good&flat),(n,F,G,section,data)
        if data:
            assert flat>>check_pair(data)&1
            hit["success"]+=1
        else:
            hit["infeasible"]+=1
    found=product_basis(n,G)
    assert len(basis(map(check_pair,found)))==len(found)==expected
    mask=coefficient_mask(n,G)
    if expected==m:
        assert mask is None
        hit["all"]+=1
    else:
        assert mask and all((u&mask).bit_count()%2==0 for u in indexbits(good))
        status,x,info,_=solve(n,G)
        assert status==("verified" if any(
            not values(G,y) for y in range(1<<n)) else "zero")
        if x is not None:
            assert not values(G,x)
        hit[info[1]]+=1
    # Independent separated case on the original system.
    status,x,_=choose(n,F[:-1],F[-1]^{0},propose)
    expected_words={y for y in range(1<<n) if not values(F,y)}
    assert (status=="zero" and not expected_words) or (
        status=="verified" and x in expected_words)
    hit["family"]+=1


if __name__=="__main__":
    rng=Random(1420)
    hit=Counter()
    sections=flats(4)
    assert len(sections)==308
    n=3
    guards=[subsets([a]+[a|b for b in units(n)[i+1:]]) for i,a in enumerate(units(n))]
    for R in product(*guards):
        for i,q in enumerate(subsets(terms(n,2))):
            check(n,list(R)+[q],rng,sections if i==127 else rng.sample(sections,3),hit)
    print("three variables",sorted(hit.items()),flush=True)
    hit.clear()
    for n in range(4,8):
        for trial in range(40):
            R=[{a for a in [x]+[x|y for y in units(n)[i+1:]] if rng.randrange(2)}
               for i,x in enumerate(units(n))]
            q={t for t in terms(n,2) if rng.randrange(2)}
            tests=[]
            for _ in range(5):
                pins=[(rng.randrange(1,2<<(n)),rng.randrange(2)) for _ in range(n//2)]
                flat=sum(all((u&a).bit_count()%2==b for a,b in pins)<<u
                         for u in range(2<<n))
                tests.append((flat,pins))
            check(n,R+[q],rng,tests,hit)
    print("four through seven",sorted(hit.items()))
