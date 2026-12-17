"""Count syndrome fibers in the verifier, never in the address reader."""
from collections import Counter, defaultdict
from random import Random
from itertools import combinations, product
from sys import argv
from unittest.mock import patch

from isolating_the_odd_syndromes_of_a_genuine_address import (
    bits, one_point, moment, mul, Peel, recover, ORDER,
)


def dot(a,b):
    return (a&b).bit_count()&1


def syndrome(rows,x):
    return sum(((dot(x,u)&dot(x,v))^dot(x,a))<<j
               for j,(u,v,a) in enumerate(rows))


def fibers(n,rows,q):
    S=set()
    for x in range(1<<n,2<<n):
        if dot(x,q):
            S^={syndrome(rows,x)}
    return S


def compare(reader,S):
    n = reader.n
    z=[reader.rng.randrange(ORDER+1) for _ in reader.rows]
    value=0
    for I in combinations(range(len(z)),n//2):
        coeff=sum(all(s>>i & 1 for i in I) for s in S)%2
        assert coeff==reader.coefficient(set(I))
        for i in I:
            coeff=mul(coeff,z[i])
        value^=coeff
    assert reader.evaluate(z)==value


def replay(reader,S):
    original=0 in S
    r=reader.n//2
    assert len(S)<(2<<r)
    result=0
    counts=[len(S)]
    for _ in range(1+r):
        compare(reader,S)
        if not S:
            break
        I=reader.pivot()
        assert I
        reader.peel(I)
        F=reader.flats[-1]
        G={sum(dot(v,x)<<i for i,v in enumerate(F.forms))
           for x in range(1<<r,2<<r)}
        assert len(G)==1<<r and (0 in G)==F.zero
        result^=F.zero
        bound=2*(len(S)-(1<<r))
        S=S^G
        assert len(S)<=bound
        counts.append(len(S))
    assert not S and result==original
    return counts


def random_moments():
    rng=Random(1878)
    count=good=0
    for n in (2,4,6,8):
        for j in range(64):
            rows=[(rng.getrandbits(n),rng.getrandbits(n),rng.getrandbits(n+1))
                  for _ in range(n//2+j%4)]
            q=rng.getrandbits(n+1)
            reader=Peel(n,rows,q,rng)
            S=fibers(n,rows,q)
            for I in combinations(range(len(rows)),n//2+1):
                assert reader.coefficient(I)==sum(all(s>>i&1 for i in I) for s in S)%2
            compare(reader,S)
            count+=1
            if len(S)<(2<<(n//2)):
                replay(reader,S)
                good+=1
    print("weighted leading forms, within support",count,good)


def cycle(r,key):
    """The old word is translated by key. Return only proper signed clauses."""
    assert r>=4
    triple=[]
    for i in range(r):
        triple.append((i,r+i,(i-1)%r,0))
        triple.append(((i-1)%r,r+i,(i+1)%r,1))
    clauses=[]
    for a,b,c,s in triple:
        for i,j in product((0,1),repeat=2):
            vals=i,j,1^((i^s)&j)
            clauses.append(tuple((l+1)*(-1)**(e^(key>>l&1))
                                 for l,e in zip((a,b,c),vals)))
    return clauses


def parse(n,C):
    # Infer the unique quadratic pair and the single output by its truth table.
    scopes=defaultdict(list)
    for row in C:
        scopes[tuple(sorted(abs(i)-1 for i in row))].append(row)
    forms=[]
    active=set()
    for scope,clauses in sorted(scopes.items()):
        assert len(scope)==3 and len(clauses)==4
        bad={sum(1<<(abs(i)-1) for i in row if i<0) for row in clauses}
        options=[]
        for i,j in combinations(scope,2):
            u,v=1<<i,1<<j
            for a in range(16):
                mask=sum(1<<k for h,k in enumerate((*scope,n)) if a>>h&1)
                if all(((dot(x,u)&dot(x,v))^dot(x|(1<<n),mask))==(x in bad)
                       for x in (sum(1<<k for h,k in enumerate(scope) if t>>h&1)
                                 for t in range(8))):
                    options.append((u,v,mask))
        (form,)=options
        forms.append(form)
        active.update(set(scope)-set(bits(form[0]|form[1])))
    return forms,sorted(active)


def candidate(n,C):
    rows,A=parse(n,C)
    pins={}
    for i in A:
        p=recover(n,rows,1<<i,seed=1898+i)
        if p is None:
            return None
        pins[i]=p
    value=sum(b<<i for i,b in pins.items())
    # In this family only the other member of each product can still be unknown.
    for u,v,a in rows:
        i,j=u.bit_length()-1,v.bit_length()-1
        if i in pins and j in pins:
            continue
        if j in pins:
            i,j=j,i
        assert i in pins
        step=(pins[i]^(a>>j&1))
        if step:
            assert all(k in pins or k in (j,n) for k in bits(a))
            pins[j]=dot(value|(1<<n),a)
            value|=pins[j]<<j
    if len(pins)<n or syndrome(rows,value|1<<n):
        return None
    assert all(any((value>>(abs(i)-1)&1)==(i>0) for i in row) for row in C)
    return value


def cycle_tests():
    rng=Random(8979)
    for r in (4,5,8,12):
        n=2*r
        key=rng.getrandbits(n)
        C=cycle(r,key)
        rng.shuffle(C)
        rows,A=parse(n,C)
        assert A==list(range(r)) and candidate(n,C)==key
        reader=Peel(n,rows,1<<n,rng)
        if r<=5:
            S=fibers(n,rows,1<<n)
            assert len(S)==(2<<r)-2
            counts=replay(reader,S)
            assert counts==[(2<<r)-2,1<<r,0]
            classes=Counter(len(fibers(n,rows,q)) for q in range(1<<(r+1)))
            # Restrict the challenges to the first bank plus a possible constant.
            assert all(len(fibers(n,rows,q|(b<<n))) < (2<<r)
                       for q,b in product(range(1<<r),range(2)))
            print("support on the cycle, first mixed rows",counts,dict(classes))
        else:
            assert reader.run()==1 and len(reader.flats)==2
        print("cycle",r,"old word",key,"leading evaluations",reader.calls)
    # At equality the first layer vanishes even though zero has a unique lift.
    n=8
    rows=[(1<<i,2<<i,1<<n) for i in range(0,n-2,2)]
    rows+=[(0,0,1<<(n-2)),(0,0,1<<(n-1))]
    S=fibers(n,rows,1)
    assert S==set(range(32))
    assert [x for x in range(1<<n) if not syndrome(rows,x|1<<n)]==[63]
    assert recover(n,rows,1)==0
    print("boundary",len(S),"actual/first-layer bit",1,0)


def physical_pair(first,full):
    import checking_the_old_clauses_under_every_proposed_power_address as raw
    from charging_an_affine_bucket_on_the_genuine_signed_pair import (
        root_characters, rename, relabel, satisfied,
    )
    rng=Random(9820)
    n=8
    C=cycle(4,43)
    rng.shuffle(C)
    answer=candidate(n,C)
    assert answer==43
    cols=[rng.getrandbits(25) for _ in range(n+1)]
    for i in range(n+1):
        cols[i]^=(raw.fold(cols[i])^((first>>i)&1))&1
    predicted=raw.fold(cols[0])
    for i in bits(answer):
        predicted^=raw.fold(cols[i+1])
    rows,A=parse(n,C)
    q=(first>>1)|((first&1)<<n)
    assert len(fibers(n,rows,q))<32
    assert recover(n,rows,q)==(predicted&1)
    if full:
        def encode(seed,paired):
            return (),cols,[0]+[3*(43>>i&1) for i in range(n)],[0]*(n+1),C
        with patch.object(raw,"encoding",encode),patch.object(raw,"PAIRS",()), \
             patch.object(raw,"PAD",512):
            _,_,data,_=raw.make(1878,False)
        assert data[2]==predicted
        late=raw.late
        with patch.object(late,"PAD",512):
            printer,true=late.circuit(400,source=lambda:data)
        N,clauses=printer.full()
        perm,signed=rename(N,clauses,rng)
        mask=sum(1<<(abs(perm[printer.tags[i,i]])-1) for i in range(8)
                 if root_characters()>>i&1)
        a,b=(relabel(w,perm) for w in printer.pair(true))
        assert a!=b and satisfied(signed,a,b)
        assert dot(mask,a^b)==1-(predicted&1)
        print("signed",N,len(clauses),predicted,dot(mask,a^b))
    return predicted


if __name__=="__main__":
    random_moments()
    cycle_tests()
    a,b=[physical_pair(first,"--full" in argv) for first in (6,12)]
    assert a^b==1
