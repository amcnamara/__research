"""Sample a parity by integer prefix counts of a squared Fourier sum.

Input to weighted_cut: just the signed clauses, arity, a proposed prefix
width, a sample budget and fair bits. The verifier below knows the secret.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations,combinations_with_replacement
from math import isqrt,comb
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from hidden_symmetric_words_on_a_public_noise_table import Alphabet,parity
from one_public_walk_for_all_constant_correction_sizes import (
    Protected,Schedule,dim,pair_count,satisfied,
)
from pinning_an_unsatisfied_prefix_before_choosing_the_public_parity import (
    direction,fixed_word,
)
from reading_a_parity_without_an_anchored_public_word import bit,chart,upper


def image(m,v):
    return sum(((v>>i)&(v>>j)&1)<<k for k,(i,j) in enumerate(upper(m)))


def edge(m,d):
    """Recover the unique chord, if any, using one nonzero diagonal."""
    diag=row=0
    cells=upper(m)
    for k,(i,j) in enumerate(cells):
        if i==j and d>>k&1:
            diag|=1<<i
            t=i
    if not diag:
        return
    for k,(i,j) in enumerate(cells):
        if t in (i,j) and d>>k&1:
            row|=1<<(i^j^t)
    a,b=sorted((row,row^diag))
    if image(m,a)^image(m,b)==d:
        return a,b


def weights(m,events):
    size=sum(events.values())
    assert size>0
    large=1<<(2*size-1).bit_length()
    counts=Counter()
    deg=Counter()
    for d,f in events.items():
        pair=edge(m,d)
        if pair:
            counts[pair]+=f
            for v in pair:
                deg[v]+=f
    q=1<<(large.bit_length()//2)
    assert 2*size<=q*q<8*size
    # Common denominator 16 q^2. Round the edge down and each degree up.
    w={i:1+isqrt(a-1) for i,a in deg.items()}
    signs={0:16*q*q}
    for i,j in combinations(sorted(w),2):
        d=image(m,i)^image(m,j)
        assert d not in signs
        signs[d]=-q*isqrt(counts[i,j])-w[i]*w[j]
    return signs


def square(signs):
    return_total=defaultdict(int)
    for u,a in signs.items():
        for v,b in signs.items():
            return_total[u^v]+=a*b
    return dict(return_total)


def draw(n,terms,bits):
    """Mass of a prefix by cancelling nonconstant suffix characters."""
    z=terms[0]
    h=(z-1).bit_length()
    u=bits(h+n)
    if u>=z<<n:
        return bits(n)
    a=0
    # Freeze from low to high, counting all lower order bits only once.
    bybit=defaultdict(list)
    for k,c in terms.items():
        if k:
            bybit[k.bit_length()-1].append((k,c))
    for i in range(n):
        y=sum(-v if parity(k&a) else v for k,v in bybit[i])
        side=(z+y)<<(n-1-i)
        if u<side:
            z+=y
        else:
            u-=side
            a|=1<<i
            z-=y
        assert 0<=u<z<<(n-1-i)
    return a


def extract(entry):
    m=max(max(p) for p in entry)+1
    return [entry[p] for p in upper(m)]


def packed(d,ids):
    return sum(int(bool(d&bit(u)))<<i for i,u in enumerate(ids))


def make(n,ids,terms,bits):
    a=draw(len(ids),terms,bits)
    return Cut(sum(bit(t) for i,t in enumerate(ids) if a>>i&1),(),0)


def weighted_cut(n,H,s,budget,bits):
    c=chart(n,H)
    if c is None:
        return Cut(bits(n),(),0)
    m,entry=c
    ids=extract(entry)
    data=Counter(packed(direction(n,H,s,bits(s)),ids) for _ in range(budget))
    return make(n,ids,square(weights(m,data)),bits)


def parity_sum(terms,t):
    return sum((-a if parity(k&t) else a) for k,a in terms.items())


def test(m,events,whole=False):
    signs=weights(m,events)
    terms=square(signs)
    d=m*(m+1)//2
    vertices=[image(m,i) for i in range(1<<m)]
    z=terms[0]
    pad=1<<(z-1).bit_length()
    a=signs[0]
    assert a*a<=z<2*a*a
    assert all(terms.get(k,0)<=0 for k in signs if k)
    size=sum(events.values())
    excess={}
    for u,v in combinations(vertices,2):
        diff=u^v
        t=terms.get(diff,0)
        expected=2*a*signs.get(diff,0)
        for w in vertices:
            if w not in (u,v):
                expected+=2*signs.get(u^w,0)*signs.get(v^w,0)
        assert t==expected and t<=0
        excess[diff]=Q(-t,2*pad)
        assert excess[diff]**2>=Q(events[diff],size*512**2)
    # Directly bracket the integer prefix sampler.
    if whole:
        z0=0
        for v in range(1<<d):
            b=int(f'{v:0{d}b}'[::-1],2)
            mass=parity_sum(signs,b)**2
            assert mass==parity_sum(terms,b)
            if mass:
                for u in (z0,z0+mass-1):
                    assert draw(d,terms,lambda _:u)==b
            z0+=mass
        assert z0==z<<d
    return terms,excess


def arity(m,d,F,T,K):
    """Count the actual scalar wires without allocating the print."""
    a=F.degree
    s=dim(d)
    r=2*(s+1)+1
    l=d*(d+1)//2
    fields=d+1+T*pair_count(d)
    bits=sum(F.mul(1<<i,1<<j).bit_count() for i in range(a) for j in range(a))
    value=a+(K-1)*(a*a+bits-a)
    names=m+l+(m+1)*a*(s+2)+a*(s+1)
    names+=fields*value+T//2*(2+5*(a+1))
    names+=T*d*((s-1)*(r*r+4*comb(r,2))+r)
    names+=T*d+2*(l-d)+l+6*comb(l,2)-2*d*comb(d,2)
    return 2*names-l


def shape(k):
    a=1<<(k*k-1).bit_length()
    return 1<<k,a,Alphabet(a),2*k,2*k**5


def numbered(n,H,budget,bits):
    for k in range(2,n.bit_length()):
        size=arity(*shape(k))
        if size==n:
            return weighted_cut(n,H,1<<k,budget,bits)
        if size>n:
            break
    return Cut(bits(n),(),0)


def check_spectra():
    small=3
    cases=0
    V=[image(small,i) for i in range(1<<small)]
    E=[u^v for u,v in combinations(V,2)]
    for length in (1,2,3):
        for e in combinations_with_replacement(E,length):
            test(small,Counter(e))
            cases+=1
    rng=Random(17767)
    for _ in range(32):
        test(small,Counter(rng.choices(E,k=64)),True)
    print("spectra",cases,cases*len(E),flush=True)
    for m in (2,3,4,5):
        vertices=[image(m,i) for i in range(1<<m)]
        events=Counter(a^b for a,b in combinations(vertices,2))
        _,excess=test(m,events,m<=4)
        assert len(set(excess.values()))==1
        print("complete",len(events),min(excess.values()),Q(1,2*(len(vertices)-1)),flush=True)
    # A pair of disjoint edges whose added character is not a chord.
    m=3
    e=V[0]^V[1]
    f=V[2]^V[4]
    assert not edge(m,e^f)
    assert test(m,Counter([e,f]))[0][e^f]>0


def physical():
    m=4
    field=Alphabet(4)
    modes=Schedule(16,[16,8,4,0])
    rng=Random(380)
    L=m+1+modes.steps*pair_count(m)
    k=dim(m)+2
    a=field.degree
    while True:
        data=[[rng.randrange(field.q),rng.randrange(1,field.q)] for _ in range(L)]
        R=[rng.randrange(1<<(m+1)) for _ in range(a*k)]
        F=Protected(m,fixed_word(m,13),m,R,data,field,modes)
        v,w,_=F.direct(sum((13>>j&1)<<(j*k) for j in range(a)))
        if v!=w and 0 not in (sum(v),sum(w)):
            break
    for j in range(a):
        z=1<<(j+1)
        for b in R[j*k:j*k+k-1]:
            z^=b
        R[j*k+k-1]=z
    F=Protected(m,fixed_word(m,13),m,R,data,field,modes)
    n,H=F.full()
    assert n==arity(4,4,field,8,2)
    X,Y=F.pair(13)
    assert satisfied(H,X,Y)
    H=[tuple(rng.sample(row,3)) for row in H]
    rng.shuffle(H)
    side,entry=chart(n,H)
    assert side==m
    ids=extract(entry)
    truth=packed(X^Y,ids)
    events=Counter(packed(direction(n,H,m,t),ids) for t in range(16))
    assert events[truth]==1 and events[0]==3
    terms,excess=test(m,events,True)
    for _ in range(128):
        cut=make(n,ids,terms,rng.getrandbits)
        assert cut(X)^cut(Y)==parity(packed(cut.linear,ids)&truth)
    sample=weighted_cut(n,H,m,2,rng.getrandbits)
    assert not sample.nonlinear
    print("physical",n,len(H),len(events)-1,
          min(excess[k] for k in events if k),excess[truth],flush=True)


if __name__=="__main__":
    sizes=[arity(*shape(k)) for k in (2,3,4,6,8,16)]
    assert all(a<b for a,b in zip(sizes,sizes[1:]))
    print("growing sizes",sizes,flush=True)
    check_spectra()
    physical()
