"""Direct min-cut and hidden-plane tests, including long series extensions."""
from itertools import combinations,product
from random import Random

from separating_a_hidden_plane_by_the_rank_between_choice_columns import (
    basis,projections,quotient,separation)


def paired(k):
    return [[0,4<<(i*2),8<<(i*2),(12<<(i*2))^z]
            for i in range(k) for z in (1,2)]


def separate(k):
    return [[0,4<<(i*2),8<<(i*2),(12<<(i*2))^(1+i%3)]
            for i in range(k) for _ in range(2)]


def differences(M):
    return sorted({x^y for X in M for x,y in combinations(X,2)})


def long(k,L,dense=0):
    """Each incidence triangle may sit in a much larger complete graph."""
    E=differences(paired(k))
    b=2*k+2
    for i in range(k):
        old=[0,4<<(i*2),8<<(i*2)]
        for j in range(dense):
            E.extend((1<<b)^x for x in old)
            old.append(1<<b)
            b+=1
    M=[]
    for x in E:
        prev=0
        for j in range(L):
            if j<L-1:
                nxt=1<<b
                b+=1
            else:
                nxt=x
            M.append([0,nxt^prev,1<<b])
            prev=nxt
            b+=1
    D=differences(M)
    assert len(D)==3*L*len(E)
    rng=Random(144)
    rng.shuffle(D)
    D.extend([1,2])
    # A random invertible change of basis via triangular factors.
    for s in [+1,-1]:
        H=[1<<i for i in range(b)]
        for i in range(b):
            H[i]|=rng.randrange(1<<i) if s==1 else rng.randrange(1<<(b-i-1))<<(i+1)
        def apply(x):
            out=0
            while x:
                bit=x&-x
                out^=H[bit.bit_length()-1]
                x^=bit
            return out
        D=list(map(apply,D))
    return D[:-2],D[-2:]


def rank(D):
    W={0}
    for v in D:
        W|={x^v for x in W}
    return len(W).bit_length()-1


def direct():
    """All nonempty terminal pairs, all nonempty simple rank-at-most-three inputs."""
    tests=0
    for z in range(1,128):
        D=[1+j for j in range(7) if z>>j&1]
        d=rank(D)
        for c in product(range(3),repeat=len(D)):
            S,T,U=([x for i,x in enumerate(D) if c[i]==j] for j in range(3))
            if not S or not T:
                continue
            A,B,W=separation(D,S,T)
            assert set(S)<=set(A) and set(T)<=set(B)
            assert set(A)|set(B)==set(D) and set(A).isdisjoint(B)
            best=min(rank(S+[x for i,x in enumerate(U) if m>>i&1])+
                     rank(T+[x for i,x in enumerate(U) if not m>>i&1])-d
                     for m in range(1<<len(U)))
            assert len(W)==rank(W)==best
            assert all(rank(X+W)==rank(X) for X in (A,B))
            tests+=1
    print("minima",tests)
    # Compare with exhaustive cuts on larger nonuniform matrices too.
    rng=Random(154)
    for _ in range(600):
        m=rng.randrange(4,11)
        D=rng.sample(range(1,1<<m),rng.randrange(5,14))
        S,T,U=D[:2],D[2:4],D[4:]
        A,B,W=separation(D,S,T)
        best=min(len(basis(S+[x for i,x in enumerate(U) if m>>i&1]))+
                 len(basis(T+[x for i,x in enumerate(U) if not m>>i&1]))-len(basis(D))
                 for m in range(1<<len(U)))
        assert len(W)==best
    print("varied",600)


def growth():
    for k,L,d in [(6,1,0),(6,3,0),(6,7,0),(6,2,4),(7,3,3)]:
        D,P=long(k,L,d)
        U,_,log=next(projections(D,limit=300))
        assert len(U)==2 and not any(quotient(w,U) for w in P)
        assert len(basis(D))==max(z.bit_length() for z in D)
        if L>1:
            A=set(D)
            assert all(not any(x^p in A for x in [0]+D) for p in P+[P[0]^P[1]])
        print("long",k,L,d,len(D),len(basis(D)),2*L,log,flush=True)
    # The two terminal circuits can use just one mark per projected component.
    for h in range(1,7):
        marks=[1<<j for j in range(h)]+[(1<<h)-1]
        D=differences([[0,1<<(h+2*i),2<<(h+2*i),(3<<(h+2*i))^z]
                       for i,z in enumerate(marks*8)])
        U,_,log=next(projections(D,h,limit=2000))
        assert U==sorted(marks[:-1],reverse=True)
        print("one mark",h,len(D),log)


if __name__=="__main__":
    direct()
    growth()
