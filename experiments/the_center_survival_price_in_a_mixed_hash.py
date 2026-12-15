"""No cross coordinates or satisfying words cross the reader's input boundary."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb

from a_center_in_a_signed_cross_of_solutions import (
    Combined,arm,census,center,pattern,public_rows,rates,read,source,
)
from charging_the_last_survivor_in_a_union_of_rectangles import admissible
from coded_affine_filters_on_whole_hybrid_graphs import rank
from naming_a_multiparty_dnf_term_in_public_clause_activations import verify
from one_activation_body_for_all_hashes_and_parity_masks import Alphabet,HashBody,parity
from passive_histories_on_a_public_noise_verifier import read_source


def finite():
    # Full direct enumeration, independent of the rank recurrence.
    q=16
    weights=[1<<max(0,q-2-i) for i in range(q)]
    exact=census(1,1)
    for x,a in product(range(2),range(3)):
        hist=Counter()
        for L in product(range(9),repeat=2):
            tr=[]
            for y in range(3):
                j=0
                for r in L:
                    if (r%3+r//3*y)%3:
                        break
                    j+=1
                tr.append((3**j).bit_length()-1)
            for i,h in product(range(q),repeat=2):
                c=weights[i]*weights[h]
                levels=[i+tr[a],h+tr[a]]+[(i,h)[x]+tr[y] for y in range(3) if y!=a]
                for R in range(q):
                    hist[levels[x]>=R,sum(j>=R for j in levels)]+=c
        assert hist==exact
    print("translated",6*81*q**3,sum(exact.values()),rates(1,1,exact))

    # Regardless of the number of nonzero positions in the fixed syndrome.
    comparisons=0
    for p in (2,3):
        points=list(product(range(p),repeat=2))
        want=arm(p,2,3)[3]
        for y in product(range(p),repeat=3):
            values=Counter()
            for M in product(points,repeat=3):
                s=sum(all((u*a+v*b+c)%p==0 for (u,v),c in zip(M,y,strict=True))
                      for a,b in points)
                values[s]+=1
                comparisons+=1
            assert values==want[not any(y)]
    print("matrices",comparisons)


def intervals():
    for f,k in ((1,1),(2,1),(3,2),(4,2),(5,3),(8,5),(16,10),(24,15)):
        hist=census(f,k)
        total,c=rates(f,k,hist)
        m=(1<<f)+3**k-1
        d=f+3*k
        q=1<<(2*d+4).bit_length()
        count=(1+k)**2
        w=(4*count-1).bit_length()
        w+=w%2
        valid=F((1<<w)-1,1<<w)**count
        assert 3<=valid*4<=4
        assert total[0]*valid*1536*q>=1
        assert total[1]*valid*q<=36
        assert total[0]*c[0]*valid*32*q*2**f*3**k>=1
        assert total[1]*c[1]*valid*q*2**f*3**k<=360
        if f==1:
            assert c[0]==c[1]==F(12268385481,36646374313)>F(1,m)
        else:
            assert c[1]*m<1
        if f==24:
            assert F(52631,10**19)<c[0]<=c[1]<F(52632,10**19)
            assert c[1]*m*6000000<1
        print("bits,trits",f,k,"solutions",m,"force with validity",float(total[0]*valid),
              float(total[1]*valid),"conditional",float(c[0]),float(c[1]),"relative",float(c[1]*m))


def arbitrary_filter():
    # Every pair of nonempty rectangles, regardless of correlations or overlap.
    x,y=4,3
    pts=list(product(range(x),range(y)))
    rectangles=[{(a,b) for a,b in pts if i>>a&1 and j>>b&1}
                for i in range(1,1<<x) for j in range(1,1<<y)]
    tests=0
    for t in (1,2):
        high=0
        for family in combinations(rectangles,t):
            selected=set.union(*family)
            value=sum(F(1,1<<(sum(a==i or b==j for a,b in selected)-1)) for i,j in selected)
            assert value<=t
            high=max(value,high)
            tests+=1
        assert high==t
    for r in (1,2,3):
        counts=Counter()
        for x0,y0 in pts:
            M={(j^x0,(j+y0)%y) for j in range(r)}
            for i,j in M:
                assert sum(a==i or b==j for a,b in M)==1
                counts[i,j]+=1
        assert set(counts.values())=={r} and len(counts)==x*y
    print("arbitrary",tests,"translated matchings",3*x*y)


def actual_ranks():
    for f,k in ((1,1),(4,2),(6,3),(8,5)):
        n=f+3*k
        code=Alphabet(n)
        t=max(3,n.bit_length()**2-1)
        U={center(f,k,5,b,(0,)*k) for b in range(1<<f)}
        U.update(center(f,k,5,0,a) for a in product(range(3),repeat=k))
        s=len(U)
        tags=[code.tag(x,t) for x in sorted(U)]
        r=rank(tags)
        assert s+comb(s,3)<=1<<(r-1)
        if s<=2*t:
            assert r==s
        if s<=100:
            odd=set(tags)|{a^b^c for a,b,c in combinations(tags,3)}
            assert len(odd)==s+comb(s,3)
        print("actual tags",s,2*t,r)


def records():
    completed=0
    observed=Counter()
    for s,x0,y0 in product((0,5),range(2),range(3)):
        rows=source(1,1,s,x0,(y0,))
        p=Combined(4,rows)
        j=HashBody(4,rows)
        c=center(1,1,s,x0,(y0,))
        assert p.verified(c)
        # Height exactly one on each side. At R=2 the center is alone.
        B=[(x0,1),(1,)]+[(0,)]*(p.q-3)
        T=[((-y0)%3,1),(1,)]
        for z,R in product(range(2),range(4)):
            h=p.history(R,B,T,43,z)
            trials=public_rows(p,None,h)
            original,got=read(4,trials)
            assert original==c and p.verified(original)
            good=admissible(p,h)
            assert (got is None)==(not good)
            if good:
                assert got[0] in good and got[1]==z^parity(43&p.field.tag(got[0],p.t))
            if R==2:
                assert good=={c}
                observed["mixed",got[1]]+=1
            for x in range(16):
                if p.verified(x):
                    for b in (0,1):
                        ok=verify(p,h,b,trials[b],p.complete(h,b,[x]))
                        assert ok==(x in good and b==z^parity(43&p.field.tag(x,p.t)))
                        completed+=1
        # Joint binary rows test the very same signed clauses and original word.
        H=[(2<<i)|(c>>i&1) for i in range(4)]+[0]*(j.q-5)
        for z in (0,1):
            h=j.history(4,4,H,43,z)
            trials=public_rows(j,None,h)
            data=pattern(4,read_source(HashBody(4,[]),trials[0]))
            assert center(*data)==c
            ans=z^parity(43&j.field.tag(c,j.t))
            observed["joint",ans]+=1
            for x in range(16):
                if j.verified(x):
                    for b in (0,1):
                        ok=verify(j,h,b,trials[b],j.complete(h,b,[x]))
                        assert ok==(x==c and b==ans)
                        completed+=1
    assert set(observed.values())=={12}
    print("both prints",p.n,len(p.base),j.n,len(j.base),observed,completed)

    # A signed noncentral history containing points in both arms.
    p=Combined(8,source(2,2,45,2,(2,1)))
    c=center(2,2,45,2,(2,1))
    B=[(1,1,0)]+[(1,)]*(p.q-2)
    T=[(0,1,0)]+[(1,)]*(p.J-1)
    for z in (0,1):
        h=p.history(1,B,T,731,z)
        good=admissible(p,h)
        trials=public_rows(p,None,h)
        hidden,got=read(8,trials)
        assert c==hidden and c not in good and len(good)==5
        assert got[0] in good
        for b in (0,1):
            assert not verify(p,h,b,trials[b],p.complete(h,b,[c]))
            assert verify(p,h,b,trials[b],p.complete(h,b,[got[0]]))==(b==got[1])
        print("noncentral",p.n,len(p.base),z,c,sorted(good),got)


if __name__=="__main__":
    finite()
    intervals()
    arbitrary_filter()
    actual_ranks()
    records()
