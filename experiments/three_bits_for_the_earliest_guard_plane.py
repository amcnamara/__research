"""Check a sharp first-coordinate projection and search beyond the direction basis.

The hidden guard order is used only in projection() to audit the bound. The
search itself gets the public equations or the signed clauses alone.
"""
from collections import Counter

from choosing_two_affine_factors_by_their_common_difference import (
    acquire, apply, basis, choose, column, compressed, cut, dirs, first,
    products, propose, restrict, triangular, units, values)
from filtering_a_hidden_binary_system_by_one_more_quadratic import pullback
from transporting_readouts_under_public_affine_retractions import (
    linear_chart, mixed)
from testing_public_signed_triples_without_a_complete_border import encode

def tight():
    # ac, b(c+e), cd, de, (a+b)e.
    return 5,[{5},{6,18},{12},{24},{17,18}]


def rank(F,v):
    return len(basis(column(F,v)))


def usable(n,F,v):
    return triangular(n,cut(n,F,v)[0])


def projection(n,F,P,j):
    """For a witnessing plane, check the first-bit projection on all classes."""
    V,= [W for W,R in dirs(n,F,2) if set(R)==set(P)]
    U=compressed(n,F,V)
    assert len(U)<=3
    columns={tuple(column(F,apply(U,m))) for m in range(1<<len(U))}
    projected={tuple((a>>j)&1 for a in c) for c in columns}
    occupied=[i for i in range(len(F)) if any(r[i] for r in projected)]
    assert len(occupied)<=3 and len(projected)==len(columns)==1<<len(U)
    return U,occupied


def paired(k):
    n=3*k+3
    a,b,x,*U=units(n)
    y,r,s=U[:k],U[k:2*k],U[2*k:]
    F=[{x|a},{x|b,y[0]|b,b}]
    for i in range(k):
        F+=[{r[i]|a},{s[i]|b},{y[i]|r[i],y[i]|s[i]} ^
            ({y[i]|y[i+1]} if i+1<k else set())]
    return n,F,[x]+[r[j]|s[j] for j in range(k)]


def wider():
    for k in (1,2,3,4,5,12):
        n,F,U=paired(k)
        assert first(n,F) is None
        # The first tail y1 acts only on the extra and its own guard.
        P=[p for p in column(F,8) if p]
        assert len(P)==2
        W,occupied=projection(n,F,P+[P[0]^P[1]],5)
        assert W==[8] and usable(n,F,8)
        V,= [V for V,P in dirs(n,F,2) if set(P)=={2,4,6}]
        assert compressed(n,F,V)==U
        print("chain",k,len(U),W,occupied,flush=True)
        if k>5:
            continue
        good={m for m in range(1,1<<len(U)) if usable(n,F,apply(U,m))}
        assert good==set(units(k+1))|{3<<j for j in range(k)}
        if k>=3:
            seed={3:26,4:6,5:4}[k]
            H=linear_chart(n,F,seed)
            B,= [v for v in (compressed(n,H,u) for u,_ in dirs(n,H,2)) if len(v)==k+1]
            assert all(not usable(n,H,v) for v in B)
            print("large basis misses",k,seed,B,len(good),flush=True)


def obstruction():
    n,F=tight()
    assert Counter(rank(F,w) for w in range(32))=={0:1,2:7,3:6,4:18}
    U,p=projection(n,F,[8,32,40],3)
    assert U==[1,2,8] and p==[0,1,2]
    for w in range(1,32):
        if rank(F,w)!=2:
            continue
        if w<=3:
            assert usable(n,F,w)
        else:
            assert w in (8,9,10,11)
            K,_,_=cut(n,F,w)
            assert Counter(rank(K,v) for v in range(32))=={0:2,2:18,3:12}
            assert not usable(n,F,w)
    print("sharp",U,p,flush=True)
    return mixed(n,F,2)


def checked_word(H):
    """Visit only the nonzero classes of planes of dimension at most three."""
    F=products(5,H)
    assert F and first(5,F) is None
    found=[]
    for V,P in dirs(5,F,2):
        B=compressed(5,F,V)
        if not B or len(B)>3:
            continue
        qualified=[]
        for m in range(1,1<<len(B)):
            v=apply(B,m)
            assert rank(F,v)==2
            K,G,t=cut(5,F,v)
            if not triangular(5,K):
                continue
            qualified.append(m)
            for g in G:
                n,T,lift=restrict(5,K,[g])
                status,x,_=choose(n,T,pullback(n,t,lift)^{0},propose)
                if status=="verified":
                    w=lift(x)
                    assert not values(H,w)
                    found.append((B,m,w))
                    break
        assert set(qualified)=={3,5,6}
    B,m,x=found[0]
    assert len(found)==3 and m==3
    return B,x


def signed(sign):
    # The encoder mixes the supplied sets in place. Regenerate them per sign.
    H=mixed(5,tight()[1],2)
    rows,_=encode(5,H,sign,4)
    n,R,expand,_,_=acquire(rows)
    assert n==5 and len(rows)==142
    B,x=checked_word(R)
    assert B==[17,10,28] and x==(7,3)[sign]
    word=expand(x)
    assert all(any(word[abs(i)]==int(i>0) for i in row) for row in rows)
    print("signed",sign,len(rows),B,x,flush=True)
    return rows,word


if __name__=="__main__":
    H=obstruction()
    assert checked_word(H)==([25,18,12],14)
    for sign in (0,1):
        signed(sign)
    wider()
