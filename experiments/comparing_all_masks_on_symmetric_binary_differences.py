"""Exact small concentration test with all shifts and all bit parities."""
from itertools import combinations_with_replacement
from fractions import Fraction
from functools import lru_cache


def rank(rows):
    pivots={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i not in pivots:
                pivots[i]=v
                break
            v^=pivots[i]
    return len(pivots)


def transform(a):
    h=1
    while h<len(a):
        for i in range(0,len(a),h+h):
            for j in range(i,i+h):
                x,y=a[j],a[j+h]
                a[j]=x+y
                a[j+h]=x-y
        h*=2


def levels(m):
    q=1<<m
    pairs=list(combinations_with_replacement(range(m),2))
    diag=sum(1<<k for k,(i,j) in enumerate(pairs) if i==j)
    rows=[0]*m
    last=0
    table=bytearray(1<<len(pairs))
    for u in range(1,len(table)):
        v=u^(u>>1)
        i,j=pairs[(v^last).bit_length()-1]
        last=v
        rows[i]^=1<<j
        if i!=j:
            rows[j]^=1<<i
        if v&diag:
            table[v]=rank(rows)
    for r in range(1,m+1):
        a=[int(t==r) for t in table]
        transform(a)
        val=min(a)
        target=(2-(q*q>>r),(q-1)*(q-2)) if r%2 else (-1,q-1)
        print("symmetric",m,r,a[0],val,a.count(val),flush=True)
        assert val*target[1]==a[0]*target[0]
        assert min(spectrum(m,r))==Fraction(*target)
        assert set(Fraction(v,a[0]) for v in set(a))==set(spectrum(m,r))




@lru_cache(None)
def F(n,s,t):
    """Alternating rank 2s, character of polar rank 2t."""
    assert t>=0
    if s<0 or 2*s>n or 2*t>n:
        return 0
    if s==0:
        return 1
    if t:
        return 4**s*F(n-2,s,t-1)-4**(s-1)*F(n-2,s-1,t-1)
    return 4**s*F(n-1,s,0)+(2**(n-1)-4**(s-1))*F(n-1,s-1,0)


def spectrum(m,r):
    """All normalized signs. Direct substitution of the two orientations
    of Schmidt's character tables, with row counts determined at zero."""
    q=1<<m
    u=r//2
    yield Fraction(1)
    if r%2:
        # Q-numbers. Nonzero diagonal.
        N=(q-1)*4**u*F(m-1,u,0)
        for s in range((m-1)//2+1):
            yield Fraction(-4**u*F(m-1,u,s),N)
        for s in range(1,m//2+1):
            for h in (-1,1):
                yield Fraction(4**u*(-F(m-1,u,s-1)+h*(q>>s)*F(m-2,u,s-1)),N)
    else:
        # P-numbers. Nonalternating orbit.
        for s in range((m-1)//2+1):
            yield Fraction(-F(m-1,s,u-1),(q-1)*F(m-1,s,0))
        for s in range(1,m//2+1):
            x=2**s
            W=F(m,s,0)
            for h in (-1,1):
                a=F(m-1,s,u-1)
                b=F(m,s,u)
                z=Fraction(x*a+h*b,(x+h)*W)
                yield z
                if s==1:
                    assert z==Fraction((q*q>>r)+2-(2*q if h==1 else 0),(q-1)*(q-2))
                    continue
                y=q//4
                R=F(m-2,s,u-1)
                P=F(m-2,s-1,u-1)
                c=y-x*x//4
                w=c-Fraction(h*y,x+h)
                assert z*W==x*x*R+w*P
                if m>2*s:
                    # Signed errors from cliques on the two polar spaces.
                    T=Fraction(q,x*x)-1
                    assert 0<T<=Fraction(y,x)-1
                    assert 0<=w<=2*c
                    assert abs(w)*T<=(Fraction(2*y,x)-1)*c
                    assert R*T>=-F(m-2,s,0)
                    assert w*P*T>=-c*F(m-2,s-1,0)
                    assert T*W==(q-1)*F(m-1,s,0)
                else:
                    assert R==0 and abs(w)*F(m-2,s-1,0)*(q-1)<=W


def clique(m,s):
    """All nonempty alternating shells meet the elementary clique bound."""
    N=F(m,s,0)
    assert N>0
    assert all(-N<=(2**(m-s)-1)*F(m,s,t) and
               F(m,s,t)<=N for t in range(m//2+1))


def large():
    signs=0
    for m in range(2,53):
        for s in range(1,m//2+1):
            clique(m,s)
        for r in range(1,m+1):
            q=1<<m
            bound=(Fraction(2-(q*q>>r),(q-1)*(q-2)) if r%2 else -Fraction(1,q-1))
            values=list(spectrum(m,r))
            assert min(values)==bound
            signs+=len(values)
    print("orbit comparisons",signs,flush=True)


if __name__=="__main__":
    large()
    for m in range(2,7):
        levels(m)
