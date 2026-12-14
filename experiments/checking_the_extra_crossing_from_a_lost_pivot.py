"""Check the lost-head term separately at excess one and excess two."""
from random import Random
from pricing_new_affine_links_after_a_guard_is_pinned import (
    affine, bits, polar, product, split, units, verify)


def cap(n,G,L,b,extra):
    j=(L&-L).bit_length()-1
    S=split(n,G)
    m=sum(bool(polar(g)) for g in G)
    d=sum(map(len,S))-m
    s=sum(bool(polar(g)) and sum(t^(1<<i) for t in polar(g))==L
          for i,g in enumerate(G[:j]))
    _,_,count,base,_,paid,local,free=verify(n,G,extra,L,b)
    assert paid<=base+min(count,s+int(d>1))
    if d==1:
        assert len(S)==1
    return d,s,count,paid-base,local,free


def sharp(s,d):
    n=2*s+1+2*d
    U=units(n)
    Y,z=U[s:2*s],U[2*s]
    a,b=U[2*s+1:2*s+3]
    F=[{x|y,x|w} for x,y,w in zip(U,Y,U[1:s]+[a])]
    F+=[{y|z} for y in Y]
    # One suffix plane forces the last lost head's new row to stay local.
    # Two independent suffix planes allow a further crossing.
    if d==1:
        F+=[{z|b},{a|b},set()]
    else:
        c,e=U[-2:]
        F+=[{z|b,z|c},{a|b},set(),{c|e},set()]
    assert len(split(n,F))==1 and affine(n,F)==[]
    ans=cap(n,F,z,1,[])
    assert ans==(d,s,s+1,s+d-1,2-d,0)
    print("sharp",s,d,n,ans)


def check():
    tests=0
    for n in range(2,6):
        # Every nonconstant slope at each of the first n-1 pivots.
        def extend(G):
            i=len(G)
            if i==n-1:
                yield G+[set()]
                return
            for v in range(1,1<<(n-i-1)):
                yield from extend(G+[product({1<<i},set(bits(v<<(i+1))))])
        for G in extend([]):
            for L in range(1,1<<n):
                for b in (0,1):
                    assert cap(n,G,L,b,[])[0]==1
                    tests+=1
    rng=Random(3798)
    for _ in range(500):
        n=8
        G=[product({u},set(bits(rng.randrange(1,1<<(n-i-1))<<(i+1)))
                         ^({0} if rng.randrange(2) else set()))
           for i,u in enumerate(units(n)[:-1])]+[set()]
        extra=[set(bits(rng.randrange(1<<n))) for _ in range(rng.randrange(4))]
        assert cap(n,G,rng.randrange(1,1<<n),rng.randrange(2),extra)[0]==1
    print("all unsigned",tests,"signed",500)


if __name__=="__main__":
    for s in (1,2,4,8):
        for d in (1,2):
            sharp(s,d)
    check()
