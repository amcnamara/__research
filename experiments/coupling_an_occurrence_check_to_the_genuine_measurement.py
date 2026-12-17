"""Test what an unlabelled projection of proper-clause choices remembers.

The hash has exactly the same marginal in the independent and paired trials.
Full counts and the induced law for every hash target are checked on the
reduced signed instance. Use --full for its two numbered prints.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

import checking_the_old_clauses_under_every_proposed_power_address as raw
from changing_the_parity_layer_on_the_measured_clauses import rank
from charging_an_affine_bucket_on_the_genuine_signed_pair import (
    root_characters, rename, relabel, satisfied,
)
from check_odd_syndrome_isolation_on_translated_cycles import (
    cycle, candidate, bits, dot,
)
from shortening_the_measured_clauses_before_hashing import valid,xor


def add_twins(n,old):
    C=list(old)
    for i in range(n):
        # Inputs at these three positions are x_i, x_i, 1+x_i.
        for k in range(8):
            if k not in (3,4):
                C.append(tuple((1+i+j*n)*(-1)**(k>>j&1) for j in range(3)))
    return C


def addresstest(P,x):
    return xor(P[i] for i in bits(x))


def project(Q):
    n=len(Q)//3
    return [Q[i]^Q[n+i]^Q[n+n+i] for i in range(n)]


def swap(Q,mask):
    n=len(Q)//3
    v=list(Q)
    for i in bits(mask):
        v[n+i],v[n+n+i]=Q[n+n+i],Q[n+i]
    return v


def switch(H,mask):
    rows=list(H)
    n=len(H)//6
    for i in bits(mask):
        rows[6*i:6*i+6]=[(b,a) for a,b in H[6*i:6*i+6]]
    return rows


def sample(Q,rng,r,coupled):
    # Two private occurrence columns in each of six clause slots per site.
    # Uniform columns with XOR zero. In the coupled case also prescribe two
    # independent values on the space of such columns.
    n=len(Q)//3
    cap=(1<<r)-1
    out=[]
    for i in range(n):
        # Sign masks for a and b on the six forbidden inputs.
        masks=[sum((k>>j&1)<<h for h,k in enumerate((0,1,2,5,6,7)))
               for j in (1,2)]
        # Draw uniform zero-total columns before applying the conditional fix.
        cols=[]
        for _ in range(2):
            v=[rng.getrandbits(r) for _ in range(5)]
            cols.append(v+[xor(v)])
        if coupled:
            # Flip the two pairs of coefficients on a at slots (0,2),(0,3).
            # The sign differences are respectively 10 and 01.
            for j,k in enumerate((2,3)):
                delta=(Q[(2-j)*n+i]&cap)^xor(
                    cols[d][b] for d in range(2) for b in bits(masks[j^d]))
                cols[0][0]^=delta
                cols[0][k]^=delta
        out+=list(zip(*cols))
    return out


def observed(C,Q,H,r):
    """No labels for individual local choices. Keep their actual counts."""
    n=len(Q)//3
    uses=set()
    fixed=[]
    h=[]
    for k,row in enumerate(C):
        # Raw H on the unchanged sites can be arbitrary. This test takes zero.
        pair=(0,0) if k<len(C)-6*n else H[k-len(C)]
        cols=[0,*pair]
        for j,v in enumerate(row):
            i=abs(v)-1
            if i not in uses:
                assert v>0 or i<n
                cols[j]^=Q[i]<<r
                uses.add(i)
            if v<0:
                h.append(cols[j])
        fixed.append(tuple(sorted(xor(cols[j] for j in bits(a))
                                  for a in range(1,8))))
    # The measured offset on the first old occurrences is known and fixed.
    return tuple(fixed),xor(h)&((1<<r)-1),xor(h)>>r


def counts(data):
    law={0:1}
    for table in data:
        p=defaultdict(int)
        for k,mass in law.items():
            for x in table:
                p[k^x]+=mass
        law=p
    assert sum(law.values())==7**len(data)
    return dict(law)


def check_swaps(C,Q,q0,H,x,paired):
    n=len(Q)//3
    syms,b,old=observed(C,Q,H,1)
    law=counts(syms)
    V=x+(x<<n)+((((1<<n)-1)^x)<<(2*n))
    assert valid(C,V)
    u=[a^t for a,t in zip(Q[n:2*n],Q[2*n:])]
    P=project(Q)
    z0=q0^addresstest(Q,V)
    L=sum((observed(C,swap(Q,1<<i),switch(H,1<<i),1)[1]^b)<<i for i in range(n))
    joint=Counter()
    for mask in range(1<<n):
        Y=swap(Q,mask)
        T,h,t=observed(C,Y,switch(H,mask),1)
        assert T==syms and t==old
        z=q0^addresstest(Y,V)
        assert h==b^dot(L,mask) and z==z0^addresstest(u,mask)
        assert law.get(h|((z^q0^old)<<1),0)>0
        assert project(Y)==P
        if paired:
            assert h==xor(Y[2*n:])%2
            assert z%2==(q0^h^addresstest(P,x))%2
        joint[h,z]+=1
    D=[sum((a>>j&1)<<i for i,a in enumerate(u)) for j in range(5)]
    residual=rank([L]+D)-rank([L])
    assert residual==5-int(paired)
    assert len(joint)==1<<(1+residual) and len(set(joint.values()))==1
    print("paired, target, conditional rank, support, max gap",paired,z0,residual,
          len(joint),2*(1-Fraction(1<<residual,32)))
    return z0


def generate(first):
    n=8
    old=cycle(4,43)
    rng=Random(9820)
    rng.shuffle(old)
    P=[rng.getrandbits(25) for _ in range(n+1)]
    for i in range(n+1):
        P[i]^=(raw.fold(P[i])^((first>>i)&1))&1
    cols=[rng.getrandbits(25) for _ in range(2*n)]
    a,b=cols[:n],cols[n:]
    actual=[P[0]^xor(b)]+[u^v^w for u,v,w in zip(P[1:],a,b)]+cols
    return add_twins(n,old),actual


def pair(first,full):
    n=8
    C,cols=generate(first)
    q0,*Q=map(raw.fold,cols)
    # The old control is deliberately soluble. No oracle supplies x.
    x=candidate(n,C[:-6*n])
    assert x==43
    z,z2=[check_swaps(C,Q,q0,sample(Q,Random(4),1,k),x,k)
           for k in (False,True)]
    assert z==z2 and z in (4,5)
    if full:
        V=x+(x<<n)+((((1<<n)-1)^x)<<(2*n))
        def encode(seed,paired):
            return (),cols,[0]+[3*(V>>i&1) for i in range(3*n)],[0]*(3*n+1),C
        with patch.object(raw,"encoding",encode),patch.object(raw,"PAIRS",()), \
             patch.object(raw,"PAD",1024):
            _,_,data,_=raw.make(1878,False)
        assert data[2]==z
        late=raw.late
        with patch.object(late,"PAD",1024):
            f,true=late.circuit(400,source=lambda:data)
        N,clauses=f.full()
        perm,T=rename(N,clauses,Random(199))
        mask=sum(1<<(abs(perm[f.tags[i,i]])-1) for i in range(8)
                 if root_characters()>>i&1)
        a,b=(relabel(w,perm) for w in f.pair(true))
        assert a!=b and satisfied(T,a,b)
        assert dot(mask,a^b)==1-z%2
        print("signed pair",N,len(T),z,dot(mask,a^b))
    return z


def marginal():
    class Tape:
        def __init__(self,w):
            self.w=w
        def getrandbits(self,r):
            u=self.w&1
            self.w>>=1
            return u
    for k in (False,True):
        H=Counter(tuple(sample([0,a,b],Tape(i),1,k)) for a,b in product((0,1),repeat=2)
                  for i in range(1024))
        assert len(H)==1024 and set(H.values())=={4}
        print("paired, equal hash matrices, multiplicity",k,len(H),set(H.values()))


if __name__=="__main__":
    marginal()
    assert pair(6,"--full" in argv)==4
    assert pair(12,"--full" in argv)==5
