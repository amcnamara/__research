"""Use the first reachable layer after putting one product name in each clause.

The count and the comparison to the occurrence cycles are checks, never
additional input to the reader. Clause signs are standard signed integers.
"""
from collections import Counter
from itertools import product, combinations
from random import Random

from isolating_the_odd_syndromes_of_a_genuine_address import (
    Peel, one_point, bits, mul, det, ORDER,
)
from check_odd_syndrome_isolation_on_translated_cycles import (
    cycle, dot, physical_pair,
)


def false(n,lit):
    return 1 << (abs(lit)-1) | ((lit>0)<<n)


class ClauseLayer(Peel):
    """Use the natural number of private names as the pivot size."""
    def __init__(self,n,C,q,rng):
        m=len(C)
        self.n=2*m   # inherited pivot and peel use self.n//2
        self.sites=n
        self.rows=range(2*m)
        self.clauses=[tuple(false(n,v) for v in t) for t in C]
        self.q,self.rng,self.calls=q,rng,0
        self.flats=[]

    def coefficient(self,indices):
        n=self.sites
        S=set(indices)
        v=0
        if all(2*j in S or 2*j+1 in S for j in range(len(self.clauses))):
            single=[self.q]
            double=[]
            for j,(a,b,c) in enumerate(self.clauses):
                if 2*j+1 in S:
                    single.append(c)
                    if 2*j in S:
                        double.append((a,b))
            assert len(double)<=1
            v=one_point(n,single)
            if double:
                v^=one_point(n,single+list(double[0]))
        for F in self.flats:
            v^=F.moment(S)
        return v

    def evaluate(self,z):
        self.calls+=1
        n=self.sites
        local=[[1,1] for _ in range(n)]
        for j,(_,_,c) in enumerate(self.clauses):
            i=next(bits(c))
            for b in (0,1):
                local[i][b]=mul(local[i][b],z[2*j]^(z[2*j+1] if b^(c>>n) else 0))
        # Sum the product and q times the product over all old inputs.
        mass,weighted=1,self.q>>n
        for i,(x,y) in enumerate(local):
            weighted=mul(weighted,x^y)^(mul(mass,y) if self.q>>i&1 else 0)
            mass=mul(mass,x^y)
        for F in self.flats:
            weighted^=F.leading(z)
        return weighted


def bound(n,C,q):
    """Sum ranks over all complementary partitions of the clause pairs."""
    t=Counter(abs(z)-1 for _,_,z in C)
    assert len(t)==n and q
    counts=Counter({(0,0):1})
    for j,d in t.items():
        after=Counter()
        for (flag,s),w in counts.items():
            hit=q>>j&1
            after[flag|hit,s]+=w
            after[flag|(2*hit),s]+=w
            after[flag,s+1]+=w*((1<<d)-2)
        counts=after
    def rank(flag,s):
        if flag==3:
            return 2<<s
        if flag or q==1<<n:
            return 1<<s
        return 1<<(s-1)
    return sum(w*rank(*k) for k,w in counts.items() if w)


def syndrome_data(C,x):
    c=bad=0
    for j,row in enumerate(C):
        a,b,t=[(x>>(abs(i)-1)&1)^(i>0) for i in row]
        c|=t<<j
        bad|=(a&b&t)<<j
    return c,bad


def graph(C,x):
    # Coordinates in contiguous halves here.
    m=len(C)
    c,bad=syndrome_data(C,x)
    return sum(1<<(e|(((e&c)^bad)<<m)) for e in range(1<<m))


def force():
    C=[tuple(j*(-1)**(i>>(j-1)&1) for j in (1,2,3)) for i in range(1,8)]
    assert [x for x in range(8) if not syndrome_data(C,x)[1]]==[0]
    sizes=Counter()
    restricted=Counter()
    m=len(C)
    masks=[sum(((1<<(1<<i))-1)<<j for j in range(0,1<<(2*m),2<<i))
           for i in range(2*m)]
    heavy=sum(1<<i for i in range(1<<(2*m)) if i.bit_count()>=2*m-9)
    for order in product(range(3),repeat=m):
        D=[row[i:]+row[:i] for row,i in zip(C,order)]
        G=[graph(D,x) for x in range(8)]
        support=0
        for g in G:
            support^=g
        sizes[support.bit_count()]+=1
        # A nonzero ANF coefficient at degree >= 2m-9 gives moment degree <= 9.
        profile=support
        for i,mask in enumerate(masks):
            profile^=(profile&mask)<<(1<<i)
        assert profile&heavy
        for q in range(8,16):
            T=0
            for x,g in enumerate(G):
                if dot(q,8|x):
                    T^=g
            assert T&1
            if len({abs(row[2]) for row in D})==3:
                assert T.bit_count()>=bound(3,D,q)
            restricted[T.bit_count()]+=1
    print("seven exclusions",sum(sizes.values()),min(sizes),max(sizes),
          "true pins",sum(restricted.values()),min(restricted),max(restricted))


def rank(rows):
    pivots={}
    for a in rows:
        while a:
            h=a.bit_length()
            if h not in pivots:
                pivots[h]=a
                break
            a^=pivots[h]
    return len(pivots)


def check_small():
    rng=Random(1778)
    tests=qualify=0
    for m in (3,4):
        for _ in range(48):
            C=[]
            for j in range(m):
                row=tuple(k*rng.choice((-1,1)) for k in (1,2,3))
                i=(j+1)%3
                C.append(row[i:]+row[:i])
            q=rng.randrange(1,16)
            R=ClauseLayer(3,C,q,rng)
            G=0
            for x in range(8):
                if dot(x|8,q):
                    G^=graph(C,x)
            S=list(bits(G))
            # Convert monomial masks and precompute their evaluation columns.
            A=range(2*m)
            masks={}
            for h in range(1+m):
                for I in combinations(A,h):
                    mask=sum(1<<((i//2)+(i%2)*m) for i in I)
                    masks[I]=sum(1<<k for k,y in enumerate(S) if y&mask==mask)
            total=0
            for h in range(m+1):
                cols=list(combinations(A,m-h))
                total+=rank(sum(dot(masks[I],masks[J])<<j for j,J in enumerate(cols))
                            for I in combinations(A,h))
            assert total==bound(3,C,q)<=len(S)
            z=[rng.randrange(ORDER+1) for i in A]
            weighted=0
            for h in (m-1,m,m+1):
                for I in combinations(A,h):
                    mask=sum(1<<((i//2)+(i%2)*m) for i in I)
                    v=sum(mask&y==mask for y in S)%2
                    assert v==R.coefficient(I)
                    if h==m:
                        for i in I:
                            v=mul(v,z[i])
                        weighted^=v
            assert R.evaluate(z)==weighted
            if len(S)<2<<m:
                assert R.run()==int(0 in S)
                qualify+=1
            tests+=1
    print("independent ranks, weighted forms, qualified",tests,qualify)


def paired():
    n=8
    C=cycle(4,43)
    C=[row[i:]+row[:i] for j,row in enumerate(C) for i in [j%4%3]]
    assert [x for x in range(1<<n) if not syndrome_data(C,x)[1]]==[43]
    assert min(Counter(abs(t[2]) for t in C).values())>=2
    for first in (6,12):
        q=first>>1
        R=ClauseLayer(n,C,q,Random(127))
        I=R.pivot()
        assert len(I)==len(C) and R.coefficient(I)
        lower=bound(n,C,q)
        assert lower>2<<len(C)
        actual=physical_pair(first,False)
        count=0
        for x in range(1<<n):
            if not dot(x,q):
                continue
            value=1
            for row in C:
                M=[[0]*3 for _ in range(3)]
                for j,lit in enumerate(row):
                    M[j][j]=1
                    M[j][(j+1)%3]=dot(x|1<<n,false(n,lit))
                value&=det(M)
            count^=value
        assert count==actual%2
        print("same translated word and first row",actual,"pivot",len(I),
              "minimum support vs cutoff",lower,2<<len(C),"cycle bit",count)


if __name__=="__main__":
    check_small()
    force()
    paired()
