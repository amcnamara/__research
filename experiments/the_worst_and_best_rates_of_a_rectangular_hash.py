"""Count both width controls, signs, raw witnesses, and translated product tests."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from choosing_a_hash_for_signed_three_way_choices import cube, sum_table
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows,verify
from one_activation_body_for_all_hashes_and_parity_masks import parity
from one_signed_body_for_two_projection_widths import Pair,grouping,read,solve,split,unpack


def allowed(x,clauses):
    return all(any((x>>(abs(i)-1)&1)^(i<0) for i in c) for c in clauses)


def dot(rows,u,p):
    return all((r[0]+sum(a*b for a,b in zip(r[1:],u,strict=True)))%p==0 for r in rows)


def brute(p,h):
    rows=p.parse(h)
    if rows is None:
        return []
    good=[]
    for x in range(1<<p.names):
        if not allowed(x,p.source):
            continue
        u=[x>>i&1 for i in p.B]
        v=[(s^sum((x>>k&1)<<d for d,k in enumerate(K))).bit_length()-1 for K,s in p.T]
        assert unpack(p.B,p.T,u,v)==x
        if dot(rows[0],u,2) and dot(rows[1],v,3):
            good.append(x)
    return good


def verify_trial(p,h,x):
    trials=public_rows(p,None,h)
    mask=sum(a<<i for i,a in enumerate(h[p.start:-1]))
    ans=h[-1]^parity(mask&p.field.tag(x,p.t))
    for b in range(2):
        assert verify(p,h,b,trials[b],p.complete(h,b,[x]))==(b==ans)


def small():
    for extra in ([],[(4,-1,2),(4,-1,-2)]):
        p=Pair(4,cube(1,5)+extra)
        assert p.B==(3,) and p.T==(((0,1,2),5),)
        S=brute(p,p.history([],[],0,0))
        fibre=Counter(x>>3 for x in S)
        assert fibre=={0:1 if extra else 3,1:3}
        raw=Counter()
        checked=0
        for i,j in product(range(3),repeat=2):
            occ=Counter()
            both=same=0
            for B in product(list(product(range(2),repeat=2)),repeat=i):
                for T in product(list(product(range(3),repeat=2)),repeat=j):
                    h=p.history(B,T,37,1)
                    good=brute(p,h)
                    occ[len(good)]+=1
                    if not extra:
                        x=solve(p.B,p.T,p.source,p.parse(h))
                        assert x in good if good else x is None
                    if i==j==1:
                        same+=int(S[0] in good and S[1] in good)
                        both+=int(S[0] in good and S[-1] in good)
                        if checked%3==0:
                            for x in S:
                                if x in good:
                                    verify_trial(p,h,x)
                                else:
                                    for b,trial in enumerate(public_rows(p,None,h)):
                                        assert not verify(p,h,b,trial,p.complete(h,b,[x]))
                    checked+=1
            M=sum(occ.values())
            f=sum(F(z,2**(b-1)) for b,z in occ.items() if b)
            raw[i,j]=F(occ[1],M),f/M
            if i==j==1 and not extra:
                assert (same,both)==(2,1)
        assert raw[1,1]==((F(13,36),F(115,288)) if extra else (F(1,3),F(497,1152)))
        print("projection sizes",fibre,"tests",checked,"rates",raw[1,1])
        if extra:
            try:
                read(4,public_rows(p,None,p.history([],[],0,1)))
            except ValueError as e:
                assert str(e)=="coupled table"
            else:
                raise AssertionError


def physical():
    p=Pair(4,cube(1,5))
    cnt=Counter()
    rng=Random(55)
    for u,v,z in product(range(p.q),range(p.q),range(2)):
        # Generate each full printed record, including nonzero unused coefficients.
        B=[tuple(rng.randrange(2) for _ in range(5)) for _ in range(u)]
        T=[tuple(rng.randrange(3) for _ in range(2)) for _ in range(v)]
        h=p.history(B,T,rng.getrandbits(p.D),z)
        if (u+v)%2:
            h=h[:p.sep]+tuple(rng.randrange(2) for _ in range(p.L*p.count))+h[p.start:]
        if p.parse(h) is None:
            cnt["invalid"]+=1
        good=brute(p,h)
        answer=read(4,public_rows(p,None,h))
        if good:
            x,a=answer
            assert x in good
            cnt[a]+=1
            verify_trial(p,h,x)
        else:
            cnt["dead"]+=1
            assert answer is None
            x=4
            for b,trial in enumerate(public_rows(p,None,h)):
                assert not verify(p,h,b,trial,p.complete(h,b,[x]))
    h=p.history([],[],19,1)
    bad=h[:p.start-p.L]+(1,)*p.L+h[p.start:]
    assert read(4,public_rows(p,None,bad)) is None
    for x in brute(p,h):
        for b,trial in enumerate(public_rows(p,None,bad)):
            assert not verify(p,bad,b,trial,p.complete(bad,b,[x]))
    trials=public_rows(p,None,h)
    changed=(trials[0],trials[1][:-1])
    try:
        read(4,changed)
    except ValueError as exc:
        assert str(exc)=="mismatched layouts"
    else:
        raise AssertionError
    print("full",p.n,p.prefix,len(p.base),8*comb(p.n,3),cnt)

    signs=197
    clauses=cube(3,signs)+list(sum_table((0,1,2),1,signs))
    clauses.extend(tuple((10+i)*(-1 if c>>i&1 else 1) for i in range(3))
                   for c in range(8) if parity(c)==0)
    p=Pair(12,clauses)
    count=[]
    for B,T in (([],[]),([(1,1,0,0)],[(0,1,0,0)]),
                ([(1,1,0,0),(0,0,1,0)],[(0,1,0,0),(1,0,1,0)]), ([(1,)],[])):
        h=p.history(B,T,51,1)
        good=brute(p,h)
        count.append(len(good))
        answer=read(12,public_rows(p,None,h))
        if good:
            assert answer[0] in good
            verify_trial(p,h,answer[0])
        else:
            assert answer is None
    assert count==[36,6,1,0]
    print("coupled within primes",p.n,p.prefix,len(p.base),count)


def pin(j,b):
    return [(j if not b else -j,a,c) for a,c in product((1,-1),(2,-2))]


def products():
    tot=0
    # All binary and ternary translated prefixes at the same grouping.
    for d,e in product(range(4),repeat=2):
        for u in product(range(2),repeat=d):
            for v in product(range(3),repeat=e):
                rows=cube(3,0)
                for j,b in enumerate(u):
                    rows.extend(pin(10+j,b))
                for j,t in enumerate(v):
                    for h in range(3):
                        if h!=t:
                            rows.append(tuple((3*j+k+1)*(-1 if k==h else 1) for k in range(3)))
                B,T=grouping(12,rows)
                assert B==(9,10,11) and all(s==0 for _,s in T)
                eq=split(B,T,rows)
                assert eq is not None
                assert sum(dot(eq[0],x,2) for x in product(range(2),repeat=3))==2**(3-d)
                assert sum(dot(eq[1],x,3) for x in product(range(3),repeat=3))==3**(3-e)
                tot+=1
    print("same positions",tot)


def tariff(m):
    return F(1,m) if m else F(0)


def charge(p,d):
    """Expected reciprocal along uniform paths, summed over all depths."""
    N=p**d
    h=[F(0)]*(1<<N)
    for v in range(1<<N):
        for i in range(d+1):
            s=p**(d-i)
            h[v]+=sum(tariff((v>>(s*j)&((1<<s)-1)).bit_count())
                      for j in range(p**i))/p**i
        assert h[v] <= (3 if p==2 else 2)
    print("one arbitrary side",p,N,len(h),max(h))
    return h


def matching():
    # Each exact-one block allows only letters 0 and 1. The corresponding
    # ungrouped binary bit is its letter. The two projections are injective.
    for k in range(1,6):
        rows=cube(k,0)
        for j in range(k):
            a,b,c=3*j+1,3*j+2,3*j+3
            y=3*k+j+1
            rows.append((a,b,-c))
            for l,r in ((-b,y),(b,-y)):
                rows.extend([(l,r,a),(l,r,-a)])
        B,T=grouping(4*k,rows)
        assert B==tuple(range(3*k,4*k)) and all(s==0 for _,s in T)
        E=[(w,z) for w in product(range(2),repeat=k) for z in product(range(3),repeat=k)
           if allowed(unpack(B,T,w,z),rows)]
        assert len(E)==2**k and all(x==y for x,y in E)
    print("matched widths",k,len(E))


if __name__=="__main__":
    small()
    products()
    matching()
    a,b=charge(2,4),charge(3,2)
    print("rectangle",max(a)*max(b))
    physical()
