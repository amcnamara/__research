"""Learn one corrected parity on every live unrestricted prefix pair.

The observations are the printed rows alone. No public gate assignments,
orientation of the two words or list of mask candidates is supplied. A
source set is needed on layouts without canonical prefix numbering.
"""

from collections import defaultdict
from itertools import combinations, product
from math import comb
from random import Random
from adding_a_local_correction_to_a_public_parity import Cut
from adding_binary_indicators_before_choosing_the_public_bit import rename, relabel
from one_public_walk_for_all_constant_correction_sizes import (
    Alphabet, Protected, Schedule, dim, pair_count, parity, satisfied,
)
from filtering_the_public_prefix_before_choosing_its_difference import (
    Probes, arity, shape, solve,
)
from decoding_two_public_words_from_an_affine_space_of_odd_moments import basis


def degree_cap(d,K):
    # Horner step: prefix of a linear combination of bit products of
    # a polynomial of degree <K times an affine input. Count pad wires,
    # selector with all steps enabled, pairs of cells and their inputs.
    return 6*dim(d)*(K.bit_length()+1)


def thin_basis(B):
    return list(basis(B).values())


def condenser(m,t):
    """The binary image of the Gabizon-Raz matrices over a tower field."""
    t=min(t,m)
    F=Alphabet((m*t*t).bit_length())
    # Only the first mt^2+1 values are needed. The tower has at least this many.
    for a in range(m*t*t+1):
        cols=[]
        x=1
        for _ in range(t):
            x=F.mul(x,a)
            y=1
            block=[0]*F.degree
            for j in range(m):
                z=y
                while z:
                    unit=z & -z
                    block[unit.bit_length()-1]|=1<<j
                    z^=unit
                y=F.mul(y,x)
            cols.extend(block)
        yield thin_basis(cols)


def low_weights(columns,d):
    yield 0
    for i in range(1,min(len(columns),d)+1):
        for s in combinations(columns,i):
            v=0
            for x in s:
                v^=x
            yield v


def probes(m,t,d):
    # Smallest of full enumeration, direct low weight and compression.
    def size(l):
        return sum(comb(l,i) for i in range(min(l,d)+1))
    t=min(m,t)
    length=t*Alphabet((m*t*t).bit_length()).degree
    if length>=m or size(m)<=(m*t*t+1)*size(length):
        if d>=m:
            yield from range(1<<m)
        else:
            yield from low_weights([1<<j for j in range(m)],d)
    else:
        for cols in condenser(m,t):
            yield from low_weights(cols,d)


def integer(a):
    bs=bytearray((len(a)+6)//8)
    for j in range(1,len(a)):
        bs[(j-1)//8]|=a[j]<<((j-1)%8)
    return int.from_bytes(bs,'little')


class Observations:
    def __init__(self,n,H,sites):
        self.test=Probes(n,H,sites)
        self.n=n
        self.occ=defaultdict(list)
        for c in self.test.body:
            for t in c:
                self.occ[t].append(c)

    def pair(self,choice):
        P=self.test
        a=solve(P.rows,sum(1<<(t-1) for i,t in enumerate(P.sites) if choice>>i&1))

        def close(values,stack):
            while stack:
                t=stack.pop()
                v=abs(t)
                if values[v]>=0:
                    if values[v]!=int(t>0):
                        return
                    continue
                values[v]=int(t>0)
                for c in self.occ[-t]:
                    u=0
                    for x in c:
                        y=values[abs(x)]
                        if y<0:
                            if u:
                                break
                            u=x
                        elif y==int(x>0):
                            break
                    else:
                        if not u:
                            return
                        stack.append(u)
            return values

        v=close([-1]*(self.n+1),[t if a>>(t-1)&1 else -t for t in P.sites])
        if v is None:
            return
        if -1 not in v[1:]:
            value=integer(v)
            return value,value
        j=v.index(-1,1)
        left=close(v.copy(),[j])
        right=close(v,[-j])
        if left is not None and right is not None and -1 not in left[1:] and -1 not in right[1:]:
            return integer(left),integer(right)


def columns(n,points):
    """Each column is a binary word on the two full readings of every test."""
    stride=(n+7)//8
    data=[z.to_bytes(stride,'little') for p in points for z in p]
    all_ones=(1<<len(data))-1
    # Complementary or repeated columns carry the same correction information.
    labels={}
    changed=set()
    lo=all_ones//3
    for j in range(n):
        y=sum(((s[j//8]>>(j%8))&1)<<i for i,s in enumerate(data))
        canonical=min(y,all_ones^y)
        if canonical and canonical not in labels:
            labels[canonical]=(j,y)
            if (y^(y>>1))&lo:
                changed.add(j)
    return dict(labels.values()),changed,lo


def insert(p,v,linear,table):
    while v:
        j=v.bit_length()-1
        if j not in p:
            p[j]=v,linear,table
            return
        x,a,b=p[j]
        v^=x
        linear^=a
        table^=b


def get(p,v,J):
    a,b=0,0
    while v:
        j=v.bit_length()-1
        if j not in p:
            return
        t,c,u=p[j]
        v^=t
        a^=c
        b^=u
    return Cut(a,J,b)


def synthesize(n,points,h,trace=None):
    """Give the first cut with the fewest addresses, merging identical columns."""
    data=[p for p in points if p[0]!=p[1]]
    if not data:
        return Cut(0,(),0)
    cols,changed,target=columns(n,data)
    p={}
    for j in sorted(changed):
        y=cols[j]
        insert(p,(y^(y>>1))&target,1<<j,0)
    if trace is not None:
        trace.update(points=len(data),distinct=len(cols),varying=len(changed),rank=len(p))
    ans=get(p,target,())
    if ans is not None:
        return ans
    # At least one named address in a useful correction must vary on a pair.
    common=sorted(set(cols)-changed)
    for r in range(2,h+1):
        for s in range(1,r+1):
            for first in combinations(sorted(changed),s):
                for rest in combinations(common,r-s):
                    J=first+rest
                    q=p.copy()
                    for mask in range(1<<r):
                        y=target*3
                        for i,j in enumerate(J):
                            y &= cols[j] if (mask>>i)&1 else ~cols[j]
                        insert(q,(y^(y>>1))&target,0,1<<mask)
                    ans=get(q,target,J)
                    if ans is not None:
                        return ans


def table(n,H,sites,a,degree,h):
    screen=Observations(n,H,sites)
    data=[]
    for u in probes(len(sites),a+h,(1+max(1,h))*degree):
        y=screen.pair(u)
        if y is None:
            return
        data.append(y)
    return data


def choose(n,H,h,bits):
    """Canonical fixed layout at growing parameters. Arbitrary formula fallback."""
    assert h>=0
    for k in range(2,n.bit_length()):
        m,d,F,_,K=shape(k)
        count=arity(*shape(k))
        if count>n:
            break
        if count==n:
            try:
                data=table(n,H,range(1,m+1),F.degree,degree_cap(d,K),h)
            except ValueError:
                break
            if data is not None:
                ans=synthesize(n,data,h)
                if ans is not None:
                    return ans
            break
    return Cut(bits(n),(),0)


def source(target):
    edges=((2,3),(4,5),(6,7),(8,10),(9,13),(11,15),(12,14),(1,3))
    return [tuple(-i if (u^target)>>(i-1)&1 else i for i in range(1,5)
                  if not (u^v)>>(i-1)&1) for u,v in edges]


def data_for_forms(field,forms):
    # The first bit of a coefficient times input is a nondegenerate pairing.
    values={}
    for a in range(field.q):
        mask=sum((field.mul(a,1<<j)&1)<<j for j in range(field.degree))
        values[mask]=a
    assert len(values)==field.q
    return [[c,values[u]] for c,u in forms]


def example(kind,target,rng):
    d=a=n=4
    field=Alphabet(a)
    modes=Schedule(field.q,[field.q])
    sets=[(0,0)]*(d+1+pair_count(d)*modes.steps)
    def step(t,low,high):
        j=d+1+pair_count(d)*t
        for h,form in enumerate([low,high]):
            sets[j+h*(2*(dim(d)+1)+1)]=form
    if kind=='triangle':
        # v on the first three positions 1,2,3 encodes a nonzero
        # low pair by its indicator. At 00 set all three bits.
        sets[1:4]=[(1,2),(1,1),(1,3)]
        sets[0]=(0,4)
        step(0,(0,1),(0,2))
        step(1,(0,2),(0,3))
    elif kind=='clique':
        # The bit-0 pairings of 5a and 10a have masks 9 and 14.
        step(0,(0,9),(0,14))
        step(1,(0,1),(0,2))
    elif kind=='one':
        sets[:4]=[(0,1<<i) for i in range(4)]
        step(0,(0,0),(0,0))
        step(1,(1,0),(0,0))
    else:
        raise ValueError(kind)
    polys=data_for_forms(field,sets)
    if kind=='clique':
        # Over this precise tower the low bit of 3a^3+15a equals
        # the product of the low bits of 5a and 10a.
        for x in range(16):
            assert (field.mul(3,field.power(x,3))^field.mul(15,x))&1 == (
                field.mul(5,x)&field.mul(10,x)&1)
        polys=[coeff+[0,0] for coeff in polys]
        for j in range(4):
            s,t=1^(j&1),1^(j>>1)
            polys[j]=[s*t,15^(t*5)^(s*10),0,3]
    width=dim(d)+2
    R=[rng.randrange(1<<(1+n)) for _ in range(a*width)]
    for i in range(a):
        r=1<<(i+1)
        for y in R[width*i:width*i+width-1]:
            r^=y
        R[width*(i+1)-1]=r
    return Protected(n,source(target),d,R,polys,field,modes)


def check_small():
    # Exhaust all binary maps with two rows and six columns.
    bank=list(condenser(6,2))
    covered=0
    for u,v in combinations(range(1,64),2):
        support=[i for i,p in enumerate(bank)
                 if len(basis([sum(parity(j&r)<<t for t,r in enumerate(p))
                               for j in (u,v)]))==2]
        assert len(support)>=1
        covered+=1
    print('maps',len(bank),covered,flush=True)
    rng=Random(547)
    for _ in range(8):
        T=[rng.getrandbits(48) for _ in range(3)]
        assert len(basis(T))==3
        assert any(len(basis([sum(parity(row&y)<<j for j,y in enumerate(P))
                              for row in T]))==3 for P in condenser(48,3))
    # Arbitrary orderings and complements, only the source set is given.
    for kind in ('one','triangle','clique'):
        target=13
        F=example(kind,target,rng)
        n,H=F.full()
        perm,scrambled=rename(n,H,rng)
        sites=sorted(map(abs,perm[1:5]))
        start=Observations(n,scrambled,sites)
        assert not start.test.rows
        points=table(n,scrambled,sites,4,degree_cap(4,len(F.polynomials[0])),2)
        info={}
        cut=synthesize(n,points,2,info)
        assert (cut is None)==(kind=='clique')
        if cut:
            assert (len(cut.nonlinear)==2)==(kind=='triangle')
        if kind=='triangle':
            assert synthesize(n,points,1) is None
        witness=F.pair(target)
        truth=tuple(relabel(v,perm) for v in witness)
        assert truth[0]!=truth[1] and satisfied(scrambled,*truth)
        assert any(set(p)==set(truth) for p in points)
        for x,y in points:
            assert satisfied(start.test.body,x,y)
            if cut:
                assert (cut(x)^cut(y))==int(x!=y)
        expected={frozenset(relabel(v,perm) for v in F.pair(i)) for i in range(16)}
        assert expected=={frozenset(p) for p in points}
        if not cut:
            pairs=set()
            for j in range(16):
                u,v,r=F.direct(F.raw(j))
                assert sum(u)==sum(v)==1 and r==2
                pairs.add((u.index(1),v.index(1)))
            assert len(pairs)==16
        print(kind,n,len(H),info,'arity',len(cut.nonlinear) if cut else None,
              'hit',sum(x^y==truth[0]^truth[1] for x,y in points),flush=True)


if __name__=='__main__':
    check_small()
