"""Odd-field visible identities, their minimum degree, and deterministic masks."""
from itertools import combinations, product


def character(j,h):
    return (-1)**((j&h).bit_count()%2)


def multiply(a,b,poly):
    q=1<<(poly.bit_length()-1)
    out=0
    while b:
        if b&1:
            out^=a
        b>>=1
        a<<=1
        if a&q:
            a^=poly
    return out


def hits(n,poly):
    q=1<<(poly.bit_length()-1)
    masks=set()
    for t in range(q):
        powers=[1]
        for _ in range(n-1):
            powers.append(multiply(t,powers[-1],poly))
        for u in range(q):
            masks.add(sum(((x&u).bit_count()%2)<<i for i,x in enumerate(powers)))
    return sorted(masks)


def value(terms,h,p):
    return sum(a*character(j,h) for j,a in terms.items())%p


def coefficient_tests():
    count=0
    for n in range(1,8):
        for w in range(1<<n):
            minimum=min(max(j.bit_count()+1,(w^j).bit_count()) for j in range(1<<n))
            assert minimum==(w.bit_count()+2)//2
            count+=1
    # All nonempty witness sets on three bits, including non-affine sets.
    for subset in range(1,256):
        words=[j for j in range(8) if subset&(1<<j)]
        unique_masks=[h for h in range(8) if len({character(w,h) for w in words})==1]
        spectrum=[j for j in range(8) if sum(character(j,h) for h in unique_masks)%3]
        assert len(spectrum)*len(unique_masks)==8
        assert set(words)<=set(j^words[0] for j in spectrum)
    return count


def hit_controls():
    n=6
    # x^7+x+1 is irreducible; powers of 2 exhaust its nonzero elements.
    poly=0b10000011
    x=1
    orbit=set()
    for _ in range(127):
        orbit.add(x)
        x=multiply(x,2,poly)
    assert x==1 and len(orbit)==127
    # Use fewer field elements only for the small exhaustive witness supports.
    tests=hits(n,poly)
    count=0
    for p in (3,5):
        for pair in combinations(range(1<<n),2):
            for coeff in (1,-1):
                T=dict(zip(pair,(1,coeff)))
                w=pair[0]^17
                success=[(h,character(w,h)) for h in tests if value(T,h,p)]
                candidates=[a for a in range(1<<n)
                            if all(character(a,h)==sign for h,sign in success)]
                assert w in candidates and len(candidates)<=2
                count+=1
    # The test can be far smaller than the cube. Use all one-term multipliers
    # on a 30-bit domain and compare the binary rank of their retained masks.
    tests=hits(30,poly)
    assert len(tests)<1<<20
    for a in (3,1234567,(1<<30)-1):
        pivots={}
        for h in tests:
            if character(a,h)<0:
                continue
            x=h
            while x and x.bit_length() in pivots:
                x^=pivots[x.bit_length()]
            if x:
                pivots[x.bit_length()]=x
        assert len(pivots)==29
    return count,len(tests)


if __name__=='__main__':
    degrees=coefficient_tests()
    tested,queries=hit_controls()
    print(f'{degrees} sharp degrees, 255 witness sets, {tested} odd-field decodings passed.')
    print(f'{queries} distinct deterministic test masks in a 30-bit cube.')
