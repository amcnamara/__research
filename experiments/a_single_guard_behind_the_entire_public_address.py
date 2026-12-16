"""Retain all formal addresses under degree-three linear and quadratic tests.

The low degree test is by symbolic pullback to one inconsistent six-bit
system. All aliases and all auxiliary positions enter the comparison.
"""
from itertools import combinations, product
from random import Random
from fractions import Fraction as Q

from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from one_corrected_parity_on_all_active_dummy_pairs import (
    Protected,example,satisfied,source,
)
from testing_unequal_private_dimensions_on_two_signed_words import (
    B,CORE,SYMBOLS,group,
)
from forced_public_choices_in_two_activation_halves import ternary
from using_one_visible_change_to_correct_the_diagonal import (
    incidence,guards,correct,
)


ALL=(1<<64)-1
ATOM=[ALL]+[sum((i>>j&1)<<i for i in range(64)) for j in range(6)]


def read(data,v):
    x=data[abs(v)]
    return x if v>0 else x^ALL


def affine(s):
    out=0
    for j,x in enumerate(ATOM):
        if s>>j&1:
            out^=x
    return out


AFFINE={affine(j) for j in range(128)}


def loss(data,c):
    a,b,d=c
    return ALL ^ (read(data,a)|read(data,b)|read(data,d))


def pullbacks(F,g,z,target):
    """Keep all 64 formal private values in parallel on each wire."""
    data=[0]*(F.last+1)
    for j in range(4):
        data[1+j]=ALL*(target>>j&1)
        data[5+j]=ALL*(z>>j&1)
    for j,b in enumerate(SYMBOLS):
        data[g+j]=affine(b)
    for i,(name,args) in F.ops.items():
        if name=='fix':
            data[i]=ALL*args[0]
        elif name=='copy':
            data[i]=read(data,args[0])
        else:
            a,b=[read(data,y) for y in args]
            if name=='xor':
                data[i]=a^b
            else:
                assert name=='and'
                data[i]=a&b
    assert all(data[i] in AFFINE for i in F.ops)
    addr=sum((read(data,t)&1)<<j for j,t in enumerate(F.addr))
    assert addr==target^z
    assert all(read(data,t) in (0,ALL) for t in F.addr)
    for choose in range(2):
        for p,t in F.tags.items():
            data[t]=read(data,F.base[p])^(choose*read(data,F.delta[p]))
            assert data[t] in (0,ALL)
        yield data.copy()


def main(seed=1857):
    rng=Random(seed)
    m=64
    target=13
    four=example('clique',target,rng)
    g=9
    old=source(target)+list(group(g))
    for i in range(5,g):
        old.extend(ternary((-i,g),m))
    for i in range(g+B,m+1):
        old.extend(ternary((-i,),m))
    # Unaltered guard truth on all private words. Exactly one nonprivate
    # name beyond the extra four address positions controls all of them.
    forbidden={loss(ATOM,c) for c in CORE}
    assert len(forbidden)==20
    assert all(any(y>>i&1 for y in forbidden) for i in range(64))
    # Third derivatives at zero exhibit an identity matrix. Thus no
    # nonzero combination can be used as a multiplier at degree three.
    for j,indices in enumerate(combinations(range(6),3)):
        face=sum(1<<sum(a<<u for u,a in zip(indices,v)) for v in product((0,1),repeat=3))
        assert [x for x in forbidden if (x&face).bit_count()%2]==[loss(ATOM,CORE[j])]

    # Each marker appears as a unit in the effective address. Other
    # positions can appear anywhere inside the intermediate chains.
    rows=[rng.getrandbits(m+1) for _ in range(16)]
    for j in range(4):
        r=1<<(j+1)|1<<(j+5)
        for i in range(4):
            r^=rows[4*j+i]
        rows[4*j]^=r
    F=Protected(m,old,4,rows,four.polynomials+four.extra,four.field,four.modes)
    n,H=F.full()
    p,C=rename(n,H,rng)
    loops=incidence(n,C)
    delta=guards(loops,C)
    bank=[correct(loops,delta,j) for j in range(6)]
    real=[relabel(z,p) for z in F.pair(target)]
    assert real[0]!=real[1] and satisfied(C,*real)
    assert sum(c(real[0])^c(real[1]) for c in bank)==5
    mismatch=0
    signs=[0]*6
    count=0
    for z in range(16):
        pair=[]
        for data in pullbacks(F,g,z,target):
            lifted=[0]*(n+1)
            value=bytearray((n+7)//8)
            for u,t in enumerate(p[1:],1):
                slot=abs(t)
                v=lifted[slot]=data[u]^(ALL*int(t<0))
                value[(slot-1)//8]|=(v&1)<<((slot-1)%8)
            assert all(v in AFFINE for v in lifted)
            losses=[v for c in C if (v:=loss(lifted,c))]
            assert len(losses)==20 and set(losses)==forbidden
            pair.append(int.from_bytes(value,'little'))
            count+=len(C)
        # The formal value Y=0 is an ordinary dummy whose failure on the
        # original clauses is essential for this comparison.
        plain=target|(z<<4)|(1<<(g-1))
        for i,b in enumerate(SYMBOLS):
            if b&1:
                plain|=1<<(g+i-1)
        assert pair==[relabel(x,p) for x in F.pair(plain)]
        assert not satisfied(C,*pair)
        a,b=pair
        mismatch+=int(a!=b)
        for j,c in enumerate(bank):
            signs[j]+=1-2*(c(a)^c(b))
        if z==0:
            assert real[0]^real[1]==a^b
    assert mismatch==12 and set(signs)=={-4}
    print('formal',m,n,len(C),count,'addresses',16,'live',mismatch,
          'mean sign',Q(signs[0],16),'old',len(old),flush=True)


if __name__=='__main__':
    main()
