"""Compress a coherent transfer, retaining the target ancilla in the score.

Matrix rows on Alice and columns on Bob are in the target subspaces.
Complete contractions by adding the missing orthogonal output coordinates.
"""
from math import isqrt
import numpy as np


def dag(x):
    return x.conj().T


def mv(rng,n,m):
    return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))


def unit(rng,n):
    return np.linalg.qr(mv(rng,n,n))[0]


def dilate(x):
    _,s,y = np.linalg.svd(x,full_matrices=True)
    assert max(s)<1+2.e-12
    s = np.pad(s,(0,len(y)-len(s)))
    return np.vstack((x,np.sqrt(np.maximum(0,1-s*s))[:,None]*y))


def pack(left,right,p,r):
    d,k = left.shape
    assert k<=r*r and p.sum()<=1+1.e-12
    U = []
    for i in range(k):
        phase,offset = divmod(i,r)
        U.append(np.roll(np.eye(r),offset,axis=0)*
                 np.exp((2j*np.pi*phase/r)*np.arange(r)))
    a = np.einsum("iab,ji,i->ajb",U,right,np.sqrt(p)).conj()
    b = np.einsum("iab,ji,i->jab",U,left,np.sqrt(p))
    X = a.reshape(r,d*r)
    Y = b.reshape(d*r,r)
    assert np.allclose(X@dag(X),p.sum()*np.eye(r))
    assert np.allclose(dag(Y)@Y,p.sum()*np.eye(r))
    D = np.einsum("aib,jab->ji",a,b)/r
    assert np.allclose(D,(left*p)@dag(right))
    return X,Y,D


def block_sum(blocks):
    return sum(
        np.kron(np.diag(np.eye(len(blocks))[k]),block) for k,block in enumerate(blocks))


def game(d,rng):
    T,R = 3,4
    r = isqrt(d-1)+1
    L = unit(rng,d)
    U = unit(rng,d)
    q = np.arange(1,d+1,dtype=float)
    q = q/(2*q.sum())
    pack(L,U,q,r)
    # Alice and Bob always have matching tags. The full reference is
    # entangled with all of them and the tag off-diagonal blocks survive.
    f = mv(rng,T*d,R)
    f /= np.linalg.norm(f)
    f = f.reshape(T,d,R)
    rho = f.reshape(T*d,R)@dag(f.reshape(T*d,R))
    assert np.linalg.norm(rho[:d,d:])>.01
    radii = [np.linalg.norm(z,2)**2 for z in f]
    optimum = sum(radii)
    for _ in range(20):
        m = int(rng.integers(1,7))
        eta = rng.random(m)
        eta /= np.linalg.norm(eta)
        # Genuinely mix different flag values on each side.
        A = unit(rng,T*d*m)[:T*m].reshape(T,m,T,d,m)
        B = unit(rng,T*d*m)[:,:T*m].reshape(T,d,m,T,m)
        D = np.einsum("a,b,satib,sjatb->sjti",eta,eta,A,B).reshape(T*d,T*d)
        assert abs(np.trace(D@rho))<optimum+1.e-11

    # For each tag test its best rank-one block, and then the same full
    # block for all states. In both cases calculate the complete output.
    for individual in (True,False):
        pairs = []
        for z in f:
            v = np.linalg.svd(z,full_matrices=True)[0]
            p = np.eye(d)[0] if individual else np.ones(d)/d
            pairs.append(pack(v,v,p,r))
        a,b = (dilate(block_sum([u[i] for u in pairs])) for i in (0,1))
        assert np.allclose(dag(a)@a,np.eye(T*d*r))
        assert np.allclose(dag(b)@b,np.eye(T*r))
        # Initial and target vectors with matching Schmidt labels.
        eta = np.eye(r)/np.sqrt(r)
        inp = np.einsum("tik,tv,ab->tiavbk",f,np.eye(T),eta).reshape(T*d*r,T*r,R)
        out = np.einsum("xi,yj,ijk->xyk",a,b,inp,optimize=True)
        target = np.zeros_like(out)
        target[:T*r,:T*d*r] = np.einsum(
            "tik,tv,ab->tavibk",f,np.eye(T),eta).reshape(T*r,T*d*r,R)
        overlap = optimum if individual else 1/d
        assert abs(np.vdot(target,out)-overlap)<1.e-10
        assert abs(np.linalg.norm(target-out)**2-2*(1-overlap))<1.e-10
    print("tagged",d,r,round(optimum,8),round(1/d,8))


if __name__ == "__main__":
    rng = np.random.default_rng(169601)
    for d in (2,3,4,5,8,9,10):
        game(d,rng)
