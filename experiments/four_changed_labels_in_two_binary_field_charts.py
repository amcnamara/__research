"""How many four-position changes can satisfy two squaring conventions?

Use an element of polynomial-basis degree one with order at least the
coefficient length. More distinct changes than the output certifies uniqueness.
"""
from collections import Counter
from itertools import product

def mul(a,b,f):
 q=1<<(f.bit_length()-1)
 r=0
 while b:
  if b&1:r^=a
  b>>=1
  a<<=1
  if a>=q:a^=f
 return r

def power(x,n,f):
 r=1
 while n:
  if n&1:r=mul(x,r,f)
  n >>=1
  if n:x=mul(x,x,f)
 return r

def primes(n):
 d=2
 while d*d<=n:
  if n%d==0:
   yield d
   while n%d==0:n//=d
  d+=1
 if n>1:yield n

def prim(f,x=2):
 n=(1<<(f.bit_length()-1))-1
 return power(x,n,f)==1 and all(power(x,n//p,f)!=1 for p in primes(n))
def bound(m,j):
 i=(m-1)//j
 return ((m-1)>>(i.bit_length()-1))+1


def translate(f):
    """f(X+1), still in little-endian coefficient order."""
    r=0
    for i in reversed(range(f.bit_length())):
        r ^= r<<1
        r ^= (f>>i)&1
    return r


def preimages(columns,target):
    """All binary inputs mapping to target under a linear map."""
    pivots={}
    null=[0]
    for i,a in enumerate(columns):
        v=1<<i
        while a:
            k=a.bit_length()
            if k not in pivots:
                pivots[k]=(a,v)
                break
            x,j=pivots[k]
            a,v=a^x,v^j
        else:
            null += [z^v for z in null]
    u=0
    while target:
        k=target.bit_length()
        if k not in pivots:return
        x,j=pivots[k]
        target,u=target^x,u^j
    for z in null:
        yield z^u


def base_chart(modulus,order):
    if order is None:
        f=modulus if prim(modulus) else translate(modulus)
        assert prim(f)
        return f
    assert order>0 and power(2,order,modulus)==1
    assert all(power(2,order//r,modulus)!=1 for r in primes(order))
    return modulus


def feasible(modulus,stats,order=None):
    """Upper list.  No promise of actual splitting or of a second chart."""
    f=base_chart(modulus,order)
    m=f.bit_length()-1
    assert m>=12
    q=1<<m
    def M(x,y):return mul(x,y,f)
    w=[0]+[bound(m,j) for j in range(1,m)]
    for x,y,z in product(*(range(1<<w[j]) for j in (1,3,5))):
        stats[5]+=1
        # x,y,z are the first three odd power sums. Solve
        # [a,x;b,y] * (e2,e4) = (c,d+s7) for the elementary functions.
        xx,yy=M(x,x),M(y,y)
        u=M(xx,xx)
        a=y^M(x,xx)
        b=z^M(x,u)
        c=z^M(y,xx)
        d=M(x,yy)^M(a,u)
        det=M(a,y)^M(x,b)
        if det==0:continue
        stats[7]+=1
        inv=power(det,q-2,f)
        e2=M(inv,M(y,c)^M(x,d))
        e4=M(inv,M(b,c)^M(a,d))
        e3=a^M(x,e2)
        h,j=M(inv,x),M(inv,a)
        # s9 as a function of t=s7 is E + F*t + h*t^2.
        E=M(x,M(u,u))^M(e3,yy)^M(e4,z)
        F=e2^M(M(x,h),yy)^M(j,z)
        cols=((M(F,1<<i)^M(h,M(1<<i,1<<i)))>>w[9] for i in range(w[7]))
        for t in preimages(cols,E>>w[9]):
            stats[9]+=1
            A=e2^M(h,t)
            B=a^M(x,A)
            C=e4^M(j,t)
            if not C:continue
            s=[0,x,xx,y,u,z,yy,t,M(u,u),E^M(F,t)^M(h,M(t,t))]
            assert s[9] < (1<<w[9])
            for k in range(10,m//2):
                v=M(s[k//2],s[k//2]) if k%2==0 else (
                    M(x,s[k-1])^M(A,s[k-2])^M(B,s[k-3])^M(C,s[k-4]))
                if v >= 1<<w[k]:break
                s.append(v)
                stats[k]+=1
            else:
                yield x,A,B,C


def split(e,f):
    # Test W^(2^m)=W modulo W^4+e1 W^3+...+e4.
    def M(x,y):return mul(x,y,f)
    u=e[::-1]
    v=u
    for _ in range(2):
        v=tuple(a^M(b,v[3]) for a,b in zip((0,)+v[:3],u))
    a,b,c,d=0,1,0,0
    for _ in range(f.bit_length()-1):
        r,s=M(c,c),M(d,d)
        a,b,c,d=(x^M(y,r)^M(z,s) for x,y,z in zip((M(a,a),0,M(b,b),0),u,v))
    return (a,b,c,d)==(0,1,0,0)


def survivors(modulus,L,verbose=False,order=None):
    f=base_chart(modulus,order)
    assert 0<L<=(order if order is not None else (1<<(f.bit_length()-1))-1)
    stats=Counter()
    v=set(feasible(modulus,stats,order))
    if verbose:print(modulus,L,sorted(stats.items()),len(v),flush=True)
    q=1<<(f.bit_length()-1)
    cs={e[-1] for e in v}
    powers={}
    x=1
    for i in range(4*L):
        if x in cs:powers[x]=i
        x<<=1
        if x>=q:x^=f
    hits=[e for e in v if e[-1] in powers]
    if verbose:print(modulus,'product',len(hits),flush=True)
    out=sorted(e for e in hits if split(e,f))
    if verbose:print(modulus,'split upper',len(out),out[:4],flush=True)
    return out

def controls():
    # The true printer at the first irreducible for each actual size.
    for m,modulus,forms,cap in ((24,16777243,480,351),(26,67108891,1344,853),
                                (26,67108935,1344,358)):
        assert modulus.bit_length()==m+1
        out=survivors(modulus,1<<(m-6),True)
        assert len(out)==cap<forms


if __name__=="__main__":
    controls()
