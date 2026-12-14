"""Affine crossing rank after one private restriction. No search for the old chart."""
from random import Random

from inserting_unary_guards_between_ordered_polar_planes import (
    add,basis,data,pack,polar,product,solver,units)
from recovering_independent_polar_components_from_mixed_rows import (
    bits,split,local_rows,thin)
from repairing_private_pairs_on_a_common_quadratic_space import mixed
from interleaving_polar_components_with_crossing_affine_equations import merge


def affine(n,F):
    _,word,_=data(n,F)
    K=solver([word(polar(f)) for f in F])[1]
    return basis(pack(add(F,k))>>1 for k in K)


def common(A,U):
    return len(A)+len(U)-len(basis(A+U))


def charge(A,C):
    """Total independent crossings, local rank, free rank, for a supplied split."""
    U=[v for block in C for v in block]
    assert len(basis(U))==len(U) and len(basis(A))==len(A)
    local=sum(common(A,V) for V in C)
    hit=common(A,U)
    return hit-local,local,len(A)-hit


def pin(n,F,L,b):
    """Impose L*x=b and remove the earliest name, numbering from the low bit."""
    j=(L&-L).bit_length()-1
    assert 0<=j<n and b in (0,1) and L>>n==0
    W=units(n-1)
    W.insert(j,None)
    forms=[{x} for x in W]
    forms[j]={u for i,u in enumerate(W) if u and L>>i&1}^({0} if b else set())
    def row(f):
        R=set()
        for m in f:
            g={0}
            for u in bits(m):
                g=product(g,forms[u.bit_length()-1])
            R^=g
        return R
    return [row(f) for f in F]


def verify(n,guards,extra,L,b):
    """Check the affine, dependent polar and zero-polar contributions separately."""
    f=pin(n,guards,L,b)
    g=pin(n,extra,L,b)
    j=(L&-L).bit_length()-1
    N=n-1
    active=[i for i,p in enumerate(guards) if polar(p)]
    collapsed=[i for i in active if not polar(f[i])]
    live=[i for i in active if polar(f[i])]
    assert all(i<=j for i in collapsed)
    for i in active:
        if i<j:
            assert (i in collapsed)==(sum(m^(1<<i) for m in polar(guards[i]))==L)
    dep=len(live)-len(thin(N,[polar(f[i]) for i in live]))
    assert 0<=dep<=int(j in live)
    C=split(N,f)
    a0=affine(N,g+[f[i] for i in range(n) if i not in active])
    a1=affine(N,g+[p for i,p in enumerate(f) if i not in collapsed])
    a2=affine(N,g+f)
    inside=affine(N,[f[i] for i in live])
    assert len(inside)<=dep and charge(inside,C)[0::2]==(0,0)
    r0,r1,r2=[charge(A,C) for A in (a0,a1,a2)]
    assert r1[0]<=r0[0]
    # Adding internal rows can turn formerly crossing rows into local ones.
    assert r2[0]-r1[0]==len(a2)-len(a1)-(r2[2]-r1[2])-(r2[1]-r1[1])
    count=sum(bool(f[i]-{0}) for i in collapsed)
    assert r2[0]<=r0[0]+count
    return dep,len(inside),count,r0[0],r1[0],r2[0],r2[1],r2[2]


def stress():
    R=Random(3741)
    out=[0]*7
    for n in range(3,10):
        for _ in range(480):
            f=[]
            for i,u in enumerate(units(n)):
                f.append(product({u}, {v for v in [0]+units(n)[i+1:] if R.randrange(2)}))
            g=[set(bits(R.randrange(1<<n))) for _ in range(R.randrange(3))]
            dep,D,c,r0,r1,r2,h,a=verify(n,f,g,R.randrange(1,1<<n),R.randrange(2))
            out=[i+int(j) for i,j in zip(out,(1,dep,D,c>0,r2>r0,r2<r0,a>0))]
    print("random",out)
    assert verify(4,[{3},{6},{12},set()],[],9,0)==(0,0,0,0,0,0,0,0)
    # A surviving dependent product creates a local affine consequence.
    assert verify(3,[{5},{6},set()],[],3,1)==(1,1,0,0,0,0,1,0)
    # One degenerate eliminated head creates its own crossing.
    assert verify(5,[{3,9},{6},set(),{24},set()],[],1,1)==(0,0,1,0,0,1,0,0)


def family(M):
    s=len(M)
    assert all(not (v&((2<<i)-1)) and not (v>>s) for i,v in enumerate(M))
    X=units(s)
    Y=[x<<s for x in X]
    z=1<<(2*s)
    f=[product({x},{y}|set(bits(m))) for x,y,m in zip(X,Y,M)]
    return f+[{y|z} for y in Y]+[set()]


def replay(s):
    n=2*s
    old=family([1<<(i+1) if i<s-1 else 0 for i in range(s)])
    src=mixed(n+1,old,37)
    assert len(split(n+1,src))==1 and not affine(n+1,src)
    for b in (0,1):
        assert verify(n+1,old,[],1<<n,b)[5]==b*(s-1)
        F=mixed(n,pin(n+1,old,1<<n,b),37)
        C=split(n,F)
        assert len(C)==s and all(len(V)==2 for V in C)
        price=charge(affine(n,F),C)
        assert price==((s-1)*b,b,0)
        O=[thin(n,[polar(f) for f in local_rows(n,F,V)]) for V in C]
        assert all(len(H)==1 for H in O)
        W=merge(n,F,O,0)
        assert W is not None and len(W.outputs)==0
        print("mixed",s,b,price,len(W.outputs),flush=True)


if __name__=='__main__':
    stress()
    for s in (2,3,4,8):
        replay(s)
