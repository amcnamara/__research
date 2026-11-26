"""Exact affine Pfaffian code weights, compressed signs, chart densities and filtrations."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from random import Random


def total(rows,mask):
    value=0
    while mask:
        bit=mask&-mask
        value^=rows[bit.bit_length()-1]
        mask^=bit
    return value


def basis(vectors):
    pivots={}
    for x in vectors:
        while x:
            j=x.bit_length()-1
            if j not in pivots:pivots[j]=x;break
            x^=pivots[j]
    return list(pivots.values())


def alternating(n,x):
    rows=[0]*n
    for k,(i,j) in enumerate(combinations(range(n),2)):
        if x>>k&1:rows[i]|=1<<j;rows[j]|=1<<i
    return rows


def matrices(n):
    for x in range(1<<(n*(n-1)//2)):yield alternating(n,x)


def pfaffians(A):
    vals=[0]*(1<<len(A))
    vals[0]=1
    for mask in range(1,len(vals)):
        if mask.bit_count()%2:continue
        bit=mask&-mask
        rem=mask^bit
        options=A[bit.bit_length()-1]&rem
        while options:
            pair=options&-options
            vals[mask]^=vals[rem^pair]
            options^=pair
    return vals


def congruence(A,V):
    return [sum((((total(A,v)&w).bit_count()&1)<<j) for j,w in enumerate(V)) for v in V]


def plus(A,B):return [a^b for a,b in zip(A,B)]


def distance(k):
    p=Fraction(1)
    for i in range(1,k+1):p*=1-Fraction(1,2**(2*i-1))
    return p


def all_codewords(n):
    supports=[s for s in range(1<<n) if s.bit_count()%2==0]
    words=[0]*len(supports)
    for j,A in enumerate(matrices(n)):
        vals=pfaffians(A)
        for i,s in enumerate(supports):words[i]|=vals[s]<<j
    current=prev=0
    length=1<<(n*(n-1)//2)
    for q in range(1,1<<len(supports)):
        gray=q^(q>>1)
        toggled=gray^prev
        current^=words[toggled.bit_length()-1]
        top=max(s.bit_count()//2 for i,s in enumerate(supports) if gray>>i&1)
        assert Fraction(current.bit_count(),length)>=distance(top)
        prev=gray
    for w,s in zip(words,supports):
        assert Fraction(w.bit_count(),length)==distance(s.bit_count()//2)
    return (1<<len(supports))-1


def compressed(m):
    U=[1<<i for i in range(m)]+[1<<m]*m
    C=[0]*m+[((1<<m)-1^(1<<i))<<m for i in range(m)]
    cases=0
    for R in matrices(m+1):
        small=pfaffians(R)
        large=pfaffians(plus(C,congruence(R,U)))
        for s in range(1<<m):
            assert large[s|(s<<m)]==small[s|((s.bit_count()%2)<<m)]
            cases+=1
    return cases


def predicted(B,W):
    """Density of Pf(B+W R W^t) for uniform alternating R."""
    n=len(B)
    F=basis(v for v in range(1<<n) if total(W,v)==0)
    restricted=congruence(B,F)
    radical=basis(i for i in range(1<<len(F)) if total(restricted,i)==0)
    if len(basis(total(B,total(F,i)) for i in radical))!=len(radical):return Fraction(0)
    size=n-len(F)-len(radical)
    assert size>=0 and size%2==0
    return distance(size//2)


def chart_tests():
    rng=Random(458)
    ncases=0
    for n in range(2,8):
        even=[s for s in range(1<<n) if s.bit_count()%2==0]
        for _ in range(12):
            chart=alternating(n,rng.getrandbits(n*(n-1)//2))
            pivot=rng.choice(even)
            initial=pfaffians(chart)
            truth=[initial[i^pivot] for i in range(1<<n)]
            while True:
                bigger=next((pivot|(1<<i)|(1<<j) for i,j in combinations(range(n),2)
                             if not pivot>>i&1 and not pivot>>j&1 and truth[pivot^(1<<i)^(1<<j)]),None)
                if bigger is None:break
                pivot=bigger
            assert pivot.bit_count()==max(i.bit_count() for i,v in enumerate(truth) if v)
            inside=[i for i in range(n) if pivot>>i&1]
            outside=[i for i in range(n) if not pivot>>i&1]
            norm=[[truth[pivot^(1<<i)^(1<<j)] if i!=j else 0 for j in range(n)] for i in range(n)]
            V=[(1<<i)+sum(norm[i][j]<<j for j in outside) for i in inside]
            C=[sum(norm[i][j]<<k for k,j in enumerate(inside)) for i in inside]
            omega=alternating(n,rng.getrandbits(n*(n-1)//2))
            r=rng.randrange(1,5)
            P=[rng.getrandbits(r) for i in range(n)]
            B=plus(C,congruence(omega,V))
            W=[total(P,v) for v in V]
            weight=0
            for R in matrices(r):
                A=plus(omega,congruence(R,P))
                observed=sum(a*b for a,b in zip(pfaffians(A),truth))%2
                formula=pfaffians(plus(B,congruence(R,W)))[-1]
                assert formula==observed
                weight+=observed
            assert Fraction(weight,2**(r*(r-1)//2))==predicted(B,W)
            ncases+=1
    return ncases


def filtration(state,n):
    orbit=[state]
    dims=[1]
    while len(orbit)<(1<<n):
        expanded=list(orbit)
        for w in orbit:
            for i in range(n):
                cre=ann=0
                for s in range(1<<n):
                    if w>>s&1:
                        if s>>i&1:ann^=1<<(s^(1<<i))
                        else:cre^=1<<(s^(1<<i))
                expanded.extend([cre,ann])
        orbit=basis(expanded);dims.append(len(orbit))
    return dims


def gaussian(n,j):
    if not 0<=j<=n:return 0
    return prod(2**n-2**i for i in range(j))//prod(2**j-2**i for i in range(j))


def isotropic(l,s,b):
    t=l-2*s
    value=0
    for a in range(min(b,t)+1):
        k=b-a
        if k>s:continue
        sym=prod(2**(2*s-i)-2**i for i in range(k))//prod(2**k-2**i for i in range(k))
        value+=gaussian(t,a)*2**(k*(t-a))*sym
    return value


@cache
def characters(l,s):
    ans=[]
    for r in range(l//2+1):
        j=l-2*r
        g=(1<<((2*r)*(2*r-1)//2))*isotropic(l,s,2*r)
        ans.append(g-sum(gaussian(l-2*i,j)*v for i,v in enumerate(ans)))
    return ans


def two_events():
    rng=Random(325)
    count=0
    for l in range(2,7):
        for _ in range(15):
            spaces=[]
            shifts=[]
            for i in range(2):
                n=2*rng.randrange(l//2+1)
                W=[]
                while len(W)<n:W=basis(W+[rng.randrange(1<<l)])
                C=alternating(n,rng.getrandbits(n*(n-1)//2))
                spaces.append(W);shifts.append(C)
            X,Y=spaces
            left={total(X,i):i for i in range(1<<len(X))}
            right={total(Y,j):j for j in range(1<<len(Y))}
            common=basis(left.keys()&right.keys())
            c=len(common)
            D=plus(congruence(shifts[0],[left[v] for v in common]),
                   congruence(shifts[1],[right[v] for v in common]))
            d=len(basis(D))//2
            joint=Fraction()
            for s in range(c//2+1):
                term=characters(c,d)[s]
                for Q in spaces:
                    n=len(Q)
                    term*=Fraction(characters(n,s)[n//2],1<<(n*(n-1)//2))
                joint+=term
            # On the full l=6 ambient space take only three large samples.
            if l==6 and _>=3:continue
            hits=0
            for A in matrices(l):
                flags=[len(basis(plus(C,congruence(A,W))))==len(W) for C,W in zip(shifts,spaces)]
                hits+=all(flags)
            assert Fraction(hits,1<<(l*(l-1)//2))==joint
            count+=1
    return count


if __name__=='__main__':
    print('all nonzero Pfaffian codewords by dimensions 1 to 5',
          [all_codewords(n) for n in range(1,6)])
    print('compressed-support identities',[compressed(m) for m in range(1,5)])
    print('full chart reductions and exact affine densities',chart_tests())
    assert filtration(1+(1<<15),4)==[1,9,16]
    for A in matrices(4):
        p=pfaffians(A)
        for shift in range(16):
            state=sum(p[s^shift]<<s for s in range(16))
            assert filtration(state,4)==[1,5,11,15,16]
    print('four-site filtered dimensions checked on GHZ and 1024 normalized twist charts')
    print('joint spinor-event Fourier predictions versus all ambient parameters',two_events())
