"""A parity on a shuffled public array with a bounded diagonal change.

The mask depends only on the recovered loops and a chosen radius.
The rational dual search below is polynomial on the promised scale
binom(d,t) <= n^c. It guards its work on arbitrary inputs.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, floor, prod
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from one_corrected_parity_on_all_active_dummy_pairs import example
from adding_binary_indicators_before_choosing_the_public_bit import rename,relabel
from reading_a_parity_without_an_anchored_public_word import chart


def kraw(n,x,j):
    return sum((-1)**u*comb(x,u)*comb(n-x,j-u)
               for u in range(j+1))


def dual(n,t):
    """For an even number 2t of moments, the zeros come in adjacent pairs."""
    assert 0<2*t<=n
    wt=[comb(n,j) for j in range(n+1)]
    den=1<<n
    best=None
    for places in combinations(range(1,n-t+1),t):
        low=[v+i for i,v in enumerate(places)]
        roots=[w for i in low for w in (i,i+1)]
        p=[prod(x-i for i in low) for x in range(-1,n+1)]
        val=sum(w*u*v for w,u,v in zip(wt,p,p[1:]))
        if best is None or val*best.denominator<best.numerator*den*p[0]*p[1]:
            best=Q(val,den*p[0]*p[1])
            support=[0]+roots
    return best,support


@lru_cache(maxsize=None)
def law(n,t):
    """Mass of every weight, before discarding the all-zero string."""
    assert t>=1 and n>=1
    if 2*t>=n:
        return tuple(Q(comb(n,j),1<<n) for j in range(n+1))
    opt,nodes=dual(n,t)
    values=[Q(0)]*(n+1)
    for x in nodes:
        others=[y for y in nodes if y!=x]
        total=sum(comb(n,j)*prod(j-y for y in others) for j in range(n+1))
        values[x]=Q(total,(1<<n)*prod(x-y for y in others))
    assert min(values)>=0 and sum(values)==1 and values[0]==opt
    for j in range(1,2*t+1):
        assert sum(p*kraw(n,i,j) for i,p in enumerate(values))==0
    assert Q(n-2*t+1,(n+1)*comb(n,t))<=opt<=Q(1,sum(comb(n,i) for i in range(t+1)))
    return tuple(values)


def counts(n,t):
    """Per-mask mass in units of 2^(-3n), followed by a fair fallback."""
    values=law(n,t)
    return [0]+[floor(v*(1<<(3*n))/((1-values[0])*comb(n,j)))
                for j,v in enumerate(values) if j]


def index(n,w,z):
    """Subset of weight w, rank z in increasing binary order."""
    assert 0<=z<comb(n,w)
    v=0
    for j in reversed(range(n)):
        p=comb(j,w)
        if z>=p:
            v|=1<<j
            z-=p
            w-=1
    assert z==w==0
    return v


def draw(n,t,bits):
    p=bits(3*n)
    for w,v in enumerate(counts(n,t)):
        if v:
            q,r=divmod(p,v)
            if q<comb(n,w):
                return index(n,w,q)
            p-=comb(n,w)*v
    return bits(n)


def answer(loops,t,bits):
    # Ignore one loop. An even nonempty diagonal still meets a retained one.
    x=draw(len(loops)-1,t,bits)
    return Cut(sum(1<<(j-1) for i,j in enumerate(loops) if x>>i&1),(),0)


def pick(n,H,t,bits,c=4):
    """Cut on given print, for the fixed promise radius t and cost power c."""
    info=chart(n,H)
    if info is not None:
        d,entry=info
        if 1<=t<=d//2 and comb(d,t)<=n**c:
            return answer([entry[i,i] for i in range(d)],t,bits)
    return Cut(bits(n),(),0)


def compare(n,t):
    # Nonzero mask weights through 2t in n retained positions can occur
    # as even changes on the n+1 original loops.
    w=counts(n,t)
    leftover=(1<<(3*n))-sum(v*comb(n,j) for j,v in enumerate(w))
    assert 0<=leftover<(1<<n)
    M=law(n,t)[0]
    excess=M/(2*(1-M))
    full=[]
    for j in range(1,min(2*t,n)+1):
        f=sum(v*kraw(n,j,i) for i,v in enumerate(w))
        bias=-Q(f,2<<(3*n))
        assert abs(bias-excess)<Q(1,2<<(2*n))
        full.append(bias)
    assert min(full)>0
    if 2*t<=n and n<20:
        assert dual(n,t)[0]==M
    return M,min(full),max(full)


def check_radius():
    cases=rows=0
    for n in range(1,19):
        for t in range(1,(n+1)//2+1):
            compare(n,t)
            cases+=1
            if n<=10:
                w=counts(n,t)
                s=0
                for v in range(1,1<<n):
                    if not w[v.bit_count()]:
                        continue
                    for z in (0,w[v.bit_count()]-1):
                        size=v.bit_count()
                        p=sum(w[i]*comb(n,i) for i in range(size))
                        r=sum(comb(b,i+1) for i,b in
                              enumerate(j for j in range(n) if v>>j&1))
                        a=p+r*w[size]+z
                        assert draw(n,t,lambda j:a)==v
                        rows+=1
                    s+=w[v.bit_count()]
                if s<1<<(3*n):
                    def last(j):
                        return s if j==3*n else 0
                    assert draw(n,t,last)==0
    print('radius',cases,'endpoints',rows,flush=True)
    for d,t in ((4,1),(4,2),(8,2),(16,3),(32,4),(64,3)):
        m,lo,hi=compare(d-1,t)
        upper=Q(1,2*(sum(comb(d-1,j) for j in range(t+1))-1))
        print('d',d,'t',t,'mass',m,'clocked',lo,hi,
              'fraction',float(lo/upper),flush=True)


def check_integer_identity():
    # Verify the exact shifted product in the Krawtchouk basis first on
    # every pair of basis rows, then at integer combinations of those rows.
    rng=Random(2910)
    seen=0
    for n in range(2,34):
        t=n//2
        size=[comb(n,i) for i in range(n+1)]
        ev=[[kraw(n,i,j) for j in range(t+1)] for i in range(n+1)]
        prev=[[sum(comb(n+1,i) for i in range(j+1)) for j in range(t+1)]]+ev[:-1]
        for i in range(t+1):
            for j in range(t+1):
                x=sum(w*l[i]*r[j] for w,l,r in zip(size,ev,prev,strict=True))
                assert x==(1<<n)*size[i]*((i==j)+2*(i<j))
                seen+=1
        for _ in range(20):
            b=[rng.randint(-10,10) for _ in range(t+1)]
            def value(row):
                return sum(x*y for x,y in zip(b,row,strict=True))
            x=sum(w*value(l)*value(r) for w,l,r in zip(size,ev,prev,strict=True))
            y=sum((v-u)*sum(b[j:])**2 for j,(u,v) in enumerate(zip([0]+size,size[:t+1])))
            assert x==(1<<n)*y
            assert (x*(n+1)*size[t]>=
                    (1<<n)*(n-2*t+1)*value(ev[0])*value(prev[0]))
    print('shifted forms',seen,flush=True)


def printed():
    F=example('clique',13,Random(7213))
    n,H=F.full()
    p,H=rename(n,H,Random(7214))
    loops=[abs(p[F.tags[i,i]]) for i in range(4)]
    d,entry=chart(n,H)
    assert d==4 and set(loops)=={entry[i,i] for i in range(4)}
    # Decode every main interval and each of the 8 fallback values.
    rows=[tuple(relabel(z,p) for z in F.pair(i)) for i in range(16)]
    hits=[0]*len(rows)
    w=counts(3,1)
    mask_count=0
    start=0
    loops=sorted(loops)
    for s in range(1,4):
        if not w[s]:
            continue
        for _ in range(comb(3,s)):
            b=answer(loops,1,lambda j:start)
            assert not b.nonlinear
            hits=[a+(b(x)^b(y))*w[s]*8 for a,(x,y) in zip(hits,rows)]
            mask_count+=1
            start+=w[s]
    for r in range(8):
        b=answer(loops,1,lambda j:start if j==9 else r)
        hits=[a+(b(x)^b(y))*((1<<9)-start) for a,(x,y) in zip(hits,rows)]
    assert pick(n,H,1,lambda j:0)==answer(loops,1,lambda j:0)
    assert all(e==0 if x==y else Q(e,4096)-Q(1,2)==compare(3,1)[1]
               for (x,y),e in zip(rows,hits))
    print('clique',n,len(H),mask_count,sorted(set(Q(e,4096) for e in hits)))


if __name__=='__main__':
    check_integer_identity()
    check_radius()
    printed()
