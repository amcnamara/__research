"""Use only supports of the singleton choices for actual old-word search.

The remaining routines check the cost of trying to get small output support
by changing the weights before projecting the occurrence syndromes.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

from three_hole_augmentations import two_sat
from isolating_the_odd_syndromes_of_a_genuine_address import mul, bits
from check_odd_syndrome_isolation_on_translated_cycles import cycle, physical_pair


def truth(row,x):
    return sum(int((x>>(abs(i)-1)&1)==(i>0))<<j for j,i in enumerate(row))


def valid(C,x):
    return all(truth(r,x) for r in C)


def solve(n,C,W,cap):
    """W[i][v] weights the i-th clause at truth pattern v=1,...,7."""
    deg=Counter(abs(v) for row in C for v in row)
    binary=[]
    copies=[]
    for row,weights in zip(C,W,strict=True):
        forced=[i for i in row if deg[abs(i)]==1]
        if forced:
            if len(forced)>1:
                return None
            binary.extend((v,v) if v in forced else (-v,-v) for v in row)
            continue
        j=next((i for i in range(3) if not weights[1<<i]),None)
        if j is None:
            copies.append(row)
            if len(copies)>cap:
                return None
        else:
            binary.append(row[:j]+row[j+1:])
    for choice in product(*copies):
        model=two_sat(n,binary+[(i,i) for i in choice])
        if model is not None:
            x=sum(1<<(i-1) for i in model)
            if valid(C,x):
                return x
    return None


def xor(it):
    p=0
    for v in it:
        p^=v
    return p


def occurrences(C):
    out=defaultdict(list)
    for j,row in enumerate(C):
        assert len(row)==len(set(map(abs,row)))==3
        for h,v in enumerate(row):
            out[abs(v)].append(3*j+h)
    return out


def checks(C):
    """One basis vector for each nonfirst occurrence of each old site."""
    cols=[0]*(3*len(C))
    h=1
    for indices in occurrences(C).values():
        for k in indices[1:]:
            cols[indices[0]]^=h
            cols[k]^=h
            h<<=1
    return cols,xor(v for r,v in zip(sum(C,()),cols) if r<0)


def weighted(C,W,cols):
    values={0:1}
    for j,weights in enumerate(W):
        assert not weights[0]
        nxt=defaultdict(int)
        for pattern,w in enumerate(weights):
            if not w:
                continue
            u=xor(cols[3*j+h] for h in bits(pattern))
            for k,a in values.items():
                nxt[k^u]^=mul(a,w)
        values={u:a for u,a in nxt.items() if a}
    return values


def force(x,offset=0):
    return [tuple((-1)**(u>>j&1)*(offset+j+1) for j in range(3))
            for u in range(8) if u!=x]


def projected_stars(C,W,rng):
    """The projection is an independent check. Search never uses a packing."""
    occ=occurrences(C)
    Z={j for j,w in enumerate(W) if not xor(w)}
    p=[0]*(len(C)*3)
    width=0
    for positions in occ.values():
        ordered=sorted(positions,key=lambda u:u//3 not in Z)
        for i in ordered[:-1]:
            if i//3 in Z:
                p[i]=1<<width
                p[ordered[-1]]^=1<<width
                width+=1
    reserved=Z | {i//3 for i,v in enumerate(p) if v}
    assert len(reserved)<=4*len(Z)
    target=[j for j,row in enumerate(C)
            if min(len(occ[abs(i)]) for i in row)>1 and
            all(W[j][b] for b in (1,2,4))]
    for _ in range(128):
        mate={}
        for v in occ.values():
            if len(v)>1:
                shift=rng.randrange(1,len(v))
                mate.update(zip(v,v[shift:]+v[:shift]))
        stars={}
        for j in target:
            pos=range(3*j,3*j+3)
            others={mate[i]//3 for i in pos}
            if len(others)>1:
                stars[j]={j}|others
        if 2*len(stars)>=len(target):
            break
    else:
        raise AssertionError("no packing in the finite trials")
    seen=set()
    packs=0
    for j,H in stars.items():
        if seen&H:
            continue
        seen|=H
        if reserved&H:
            continue
        for i in range(3*j,3*j+3):
            p[i]=p[mate[i]]=1<<width
            width+=1
        packs+=1
    assert all(xor(p[i] for i in v)==0 for v in occ.values())
    assert 26*(packs+4*len(Z))>=len(target)
    return p,packs,len(Z)


def hash_tests():
    C=force(5)
    V,t=checks(C)
    rng=Random(613)
    count=0
    for trial in range(24):
        W=[]
        for j,row in enumerate(C):
            weights=[0]+[rng.randrange(1,256) for _ in range(7)]
            if trial%3==0 and j==0:
                weights[-1]=xor(weights)
            if trial%3==1 and j==2:
                weights[-1]=xor(weights[:-1])
            if trial>0 and j>=4:
                weights=[w if i==truth(row,5) else 0 for i,w in enumerate(weights)]
            W.append(weights)
        result=weighted(C,W,V)
        true=1
        for row,w in zip(C,W):
            true=mul(true,w[truth(row,5)])
        assert result[t]==true!=0
        P,g,z=projected_stars(C,W,rng)
        push=weighted(C,W,P)
        assert len(result)>=len(push)>=1<<g and len(result)>=1<<z
        if not trial:
            print("weighted support, image, retained stars",len(result),len(push),g)
        assert solve(3,C,W,7)==5
        count+=1
    print("weighted ternaries",count)
    for k in (3,7,23,61):
        C=sum((force(1+i%7,3*i) for i in range(k)),[])
        W=[[0]+[1]*7 for _ in C]
        P,g,z=projected_stars(C,W,rng)
        assert 26*g>=len(C) and not z
        print("clauses, disjoint stars",len(C),g)


def controls():
    for r in (4,7,11):
        C=cycle(r,43)
        Random(9820).shuffle(C)
        W=[[0]+[int(v!=1) for v in range(1,8)] for _ in C]
        assert solve(2*r,C,W,0)==43
        assert solve(2*r,C,[[0]+[int(v!=2) for v in range(1,8)] for _ in C],0) is None
        assert solve(2*r,C,[[0]+[1]*7 for _ in C],2) is None
        for j in range(3):
            W[j][1]=1
        assert solve(2*r,C,W,2) is None and solve(2*r,C,W,3)==43
    # One literal forces a true value solely by having degree one.
    C=force(3)+[(-1,-2,4)]
    W=[[0]+[1]*7 for _ in C]
    assert solve(4,C,W,7)==11
    print("old word 43, same physical addresses",
          [physical_pair(f,False) for f in (6,12)])


if __name__=="__main__":
    hash_tests()
    controls()
