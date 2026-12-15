"""Independent exact and signed checks on a sum of two prefix heights."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from a_linear_union_of_signed_product_hashes import Combined,read,scale
from choosing_a_hash_for_signed_three_way_choices import cube,sum_table
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows,verify
from one_activation_body_for_all_hashes_and_parity_masks import parity
from the_worst_and_best_rates_of_a_rectangular_hash import allowed


def exact():
    # One bit and one trit. The two heights on the binary side are independent
    # geometric variables, including the final atom at Q-1.
    q,J=16,2
    weights=tuple(1<<max(0,q-2-i) for i in range(q))
    assert sum(weights)==1<<(q-1)
    flags=Counter()
    scores={}
    totals=0
    for mask in range(1,64):
        deg=[(mask>>(3*x)&7).bit_count() for x in range(2)]
        M=sum(deg)
        A=F(0)
        B=S=singletons=forced=0
        aug=last=F(0)
        for L in product(range(9),repeat=J):
            costs=[0]*3
            for a in range(3):
                for r in L:
                    if (r%3+r//3*a)%3:
                        break
                    costs[a]+=1
            Y=[[costs[a] for a in range(3) if mask>>(3*x+a)&1] for x in range(2)]
            E=[(j,x,sum(l>=j for l in Y[x])) for j in range(J+1) for x in range(2)]
            live=[z for z in E if z[-1]]
            end=[max(z for z in live if z[1]==x) for x in range(2) if deg[x]]
            G=sum(3**j for j,x,n in end if n==1)
            W=sum(3**j for j,x,n in end)
            H=sum(3**j for j,x,n in live if n==1 and 2*deg[x]<=3**j<6*deg[x])
            assert 0<=H<=min(G,6*M)
            assert 54*M*G >= (5*H-(W-G))*W
            B+=W-G
            S+=H
            A+=F(G,W)
            R=(2*W-1).bit_length()
            for events in (live,end):
                mass=sum(3**j for j,x,n in events)
                a=(2*mass-1).bit_length()
                lam=sum(F(1,1<<(a-scale(j))) for j,x,n in events)
                one=sum(F(1,1<<(a-scale(j))) for j,x,n in events if n==1)
                assert lam<=F(1,2)
                if events is live:
                    aug+=one*(1-lam)
                else:
                    lower=one*(1-lam)/2
                    last+=lower
                    assert lower>=F(G,32*W)
            got=0
            for r in range(q):
                # Histograms of the actual union size, allowing duplicate
                # rectangles. Replacing this by the ticket count would be wrong.
                h=[]
                for row in Y:
                    counts=Counter()
                    for i,w in enumerate(weights):
                        counts[sum(i+scale(y)>=r for y in row)]+=w
                    h.append(counts)
                for (k,w),(l,v) in product(h[0].items(),h[1].items()):
                    totals+=1
                    if k+l:
                        forced+=w*v*(1<<(6-k-l))
                    if k+l==1:
                        singletons+=w*v
                        if r==R:
                            got+=w*v
            assert F(got,1<<(2*q-2))>=lower
        assert 2*S>=81*M and B<=81*M and 36*A>=81
        den=81*q*(1<<(2*q-2))
        rates=F(singletons,den),F(forced,32*den)
        assert F(1,1152*q)<=rates[0]<=rates[1]<=F(36,q)
        scores[mask]=rates
        if mask in (63,57,17):
            flags[mask]=(A/81,aug/81,last/81,rates)
    print("all projections",len(scores),"total entries",totals)
    print("examples",dict(flags))
    print("minimums",min((x[0],k) for k,x in scores.items()),min((x[1],k) for k,x in scores.items()))


def height(word,rows,p):
    for j,r in enumerate(rows):
        if (r[0]+sum(a*b for a,b in zip(r[1:],word,strict=True)))%p:
            return j
    return len(rows)


def admissible(p,h):
    data=p.parse(h)
    if data is None:
        return set()
    R,B,T=data
    good=set()
    for x in range(1<<p.names):
        if not allowed(x,p.source):
            continue
        u=[x>>i&1 for i in p.B]
        v=[(s^sum((x>>k&1)<<d for d,k in enumerate(K))).bit_length()-1 for K,s in p.T]
        if height(u,B,2)+scale(height(v,T,3))>=R:
            good.add(x)
    return good


def physical():
    rng=Random(98)
    outcomes=Counter()
    signed=0
    for s in range(8):
        p=Combined(4,cube(1,s))
        # Both zero and positive heights among the letters. Neither trit nor binary
        # coordinates are converted to numbers by the reader's input API.
        B=[(0,1),(0,0),(1,1)]+[(1,)]*(p.q-4)
        T=[(2,1),(0,0)]
        for z in range(2):
            previous=set(range(16))
            for R in range(p.q):
                h=p.history(R,B,T,rng.getrandbits(p.D),z)
                good=admissible(p,h)
                assert good<=previous
                previous=good
                trials=public_rows(p,None,h)
                got=read(4,trials)
                if good:
                    assert got[0] in good
                    outcomes[got[1]]+=1
                else:
                    assert got is None
                    outcomes["empty"]+=1
                # Check raw gate equations even for violating witnesses.
                if s in (0,5) or R in (1,3):
                    mask=sum(b<<i for i,b in enumerate(h[p.start:-1]))
                    for x in [x for x in range(16) if allowed(x,p.source)]:
                        y=parity(p.field.tag(x,p.t)&mask)^z
                        for b in range(2):
                            ok=verify(p,h,b,trials[b],p.complete(h,b,[x]))
                            assert ok==(x in good and b==y)
                            signed+=1
    h=p.history(0,B,T,3,1)
    bad=h[:p.start-p.L]+(1,)*p.L+h[p.start:]
    trials=public_rows(p,None,bad)
    assert read(4,trials) is None
    for b in (0,1):
        for x in admissible(p,h):
            assert not verify(p,bad,b,trials[b],p.complete(bad,b,[x]))
    try:
        read(4,(trials[0],trials[1][:-1]))
    except ValueError:
        pass
    else:
        raise AssertionError
    print("full",p.n,p.prefix,len(p.base),8*comb(p.n,3),outcomes,signed)

    p=Combined(4,cube(1,5)+[(4,-1,2),(4,-1,-2)])
    laws=[]
    for R in range(7):
        h=p.history(R,B,T,51,1)
        good=admissible(p,h)
        trials=public_rows(p,None,h)
        laws.append(len(good))
        for x in range(16):
            for b in range(2):
                ok=verify(p,h,b,trials[b],p.complete(h,b,[x]))
                assert ok==(x in good and b==1^parity(51&p.field.tag(x,p.t)))
    print("unequal fibres",laws)

    signs=197
    clauses=cube(3,signs)+list(sum_table((0,1,2),1,signs))
    clauses.extend(tuple((10+i)*(-1 if c>>i&1 else 1) for i in range(3))
                   for c in range(8) if parity(c)==0)
    p=Combined(12,clauses)
    B=[(1,1,0,0),(0,0,1,0)]+[(1,)]*(p.q-3)
    T=[(0,1,0,0),(1,0,1,0),(1,)]+[(0,)]*(p.J-3)
    counts=[]
    for R in range(7):
        h=p.history(R,B,T,51,R&1)
        good=admissible(p,h)
        trials=public_rows(p,None,h)
        result=read(12,trials)
        counts.append(len(good))
        if good:
            x,y=result
            assert x in good
            for b in (0,1):
                assert verify(p,h,b,trials[b],p.complete(h,b,[x]))==(b==y)
        else:
            assert result is None
    assert counts[0]==36 and counts[-2:]==[1,0]
    print("both planes",p.n,p.prefix,len(p.base),counts)


if __name__=="__main__":
    exact()
    physical()
