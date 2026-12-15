"""Direct contractions on the whole physical law. No side receives a tag index."""
from itertools import product
from math import sqrt

import numpy as np


def adj(x):
    return x.conj().T


def outer(z):
    return np.outer(z,z.conj())


def pair(tag,qubit):
    # Regroup both local tag bits with their respective physical qubit.
    return np.kron(tag,qubit).reshape(3,3,2,2,3,3,2,2).transpose(
        0,2,1,3,4,6,5,7).reshape(36,36)


def separate(X,n):
    t = X.reshape(n,n,n,n)
    return np.kron(t.trace(axis1=1,axis2=3),t.trace(axis1=0,axis2=2))


def controls(sign):
    a,b,c = np.eye(3)
    tags = [np.kron(a,a),np.kron(b,(a+b)/sqrt(2)),np.kron((b+c)/sqrt(2),c)]
    vac,ab,ba,_ = np.eye(4)
    phi = (ab+ba)/sqrt(2)
    tag = sum(map(outer,tags))/3
    qubit = (outer(vac)+outer(phi))/2
    w = (np.kron(tags[0],vac)+sign*1j*np.kron(tags[2],phi))/sqrt(2)
    x = w.reshape(3,3,2,2).transpose(0,2,1,3).reshape(-1)
    P = outer(x)
    sig = pair(tag,qubit)
    rho = (sig+P)/2
    updated = (separate(sig,6)+P)/2
    tau = separate(rho,6)
    assert np.linalg.matrix_rank(sig)==np.linalg.matrix_rank(rho)==6
    assert np.linalg.matrix_rank(tau)==36
    assert np.linalg.eigvalsh(6*sig-P).min()>-1e-13
    assert np.linalg.eigvalsh(updated-2*tau/49).min()>0
    assert np.linalg.norm(tau-separate(updated,6))<1e-13
    pt = rho.reshape(6,6,6,6).transpose(0,3,2,1).reshape(36,36)
    assert np.linalg.eigvalsh(pt).min()<-.01
    assert np.linalg.matrix_rank(rho.reshape(3,2,3,2,3,2,3,2).transpose(
        0,2,4,6,1,3,5,7).reshape(81,16))>1
    return (sig,pair(separate(tag,3),qubit),pair(tag,separate(qubit,2)),
            separate(sig,6),rho,updated,tau,P)


def isometry(rng,a,b):
    return np.linalg.qr(rng.normal(size=(a,b))+1j*rng.normal(size=(a,b)))[0]


def placements(rng,eta,omega,m):
    # Differing rank is allowed. Count all local final work in the score.
    n,k,l = 6,len(eta),len(omega)
    t = n*max(k,l)
    A = isometry(rng,t*m,n*k).reshape(t,m,n,k)
    B = isometry(rng,t,n*k).reshape(t,n,k)
    C = isometry(rng,t,n*l).reshape(t,n,l)
    D = isometry(rng,m*t,n*l).reshape(m,t,n,l)
    W = np.einsum('ahxr,byr,r->ahbxy',A,B,np.sqrt(eta)).reshape(-1,n*n)
    Y = np.einsum('axs,hbys,s->ahbxy',C,D,np.sqrt(omega)).reshape(-1,n*n)
    for X in W,Y:
        assert np.linalg.norm(adj(X)@X-np.eye(n*n))<1e-13
    return adj(W-Y)@(W-Y)


def check():
    rng = np.random.default_rng(1805)
    tested = 0
    gap = 10
    for sign in (-1,1):
        X = controls(sign)
        for m in (1,2,3):
            for p,q in [([1],[1]),([.2,.8],[.5,.1,.4]),([.5,0,.5],[.9,.1])]:
                for _ in range(3):
                    diff = placements(rng,p,q,m)
                    vals = [np.trace(x@diff).real for x in X]
                    e2,d1,d2,d,u,v,t,a = vals
                    assert d<=d1+d2+1e-12
                    assert abs((a+e2)/2-u)<1e-12
                    assert abs((a+d)/2-v)<1e-12
                    assert 2*t/49<=v+1e-12
                    gap = min(gap,d1+d2-d)
                    tested += 1
    print("all work",tested,"smallest product slack",round(float(gap),9))
    # Tight: switch one coordinate by transmitting a deterministic common bit
    # with no change on the spectator factor. X and Y are the two true bits.
    for probs in ([.5,.5],[.75,.25]):
        loss = sum(2*p*q for i,p in enumerate(probs) for j,q in enumerate(probs) if i!=j)
        assert loss>0
        assert [0,loss,0,loss]==[0,4*probs[0]*probs[1],0,4*probs[0]*probs[1]]


def joint_probe():
    rng = np.random.default_rng(3051)
    # On two copies rotate the local bases, write a wire conditional on
    # BOTH local coordinates and preserve the two basis labels in the work.
    # No rotation, location or flag depends on the hidden component.
    L,R = isometry(rng,6,6),isometry(rng,6,6)
    basis = np.kron(L,R)
    f,g = [np.stack([isometry(rng,2,1)[:,0] for _ in range(36)])
           .reshape(6,6,2) for _ in range(2)]
    z = f[:,:,None,None]-g[None,None,:,:]
    cost = (abs(z)**2).sum(-1).transpose(0,2,1,3).reshape(36,36)
    for sign in (-1,1):
        sig,_,_,sep,rho,updated,tau,P = controls(sign)
        def diag(x):
            return np.diag(adj(basis)@x@basis).real
        def loss(x,y):
            return diag(x)@cost@diag(y)
        gaps = []
        for src,dst in [(sig,rho),(sep,updated)]:
            avg = sum(loss(x,y) for x,y in product((src,P),repeat=2))/4
            assert abs(avg-loss(dst,dst))<1e-12
            gaps.append(avg)
        assert 2*loss(tau,tau)/49 <= loss(updated,updated)+1e-12
        print("two-copy probe",sign,[round(float(x),8) for x in gaps])


def negatives():
    # An illicit copy of the input in a would-be prior lets Bob write the
    # same flag. Independent preparation with the same marginal loses it.
    err = lambda x,y:2*int(x!=y)
    assert sum(err(x,x) for x in (0,1))==0
    assert sum(err(x,y) for x,y in product((0,1),repeat=2))/4==1
    # A correlated pair of left trits, Bob constant. One true flag fires on 00.
    joint = sum(err(x==0,0) for x in range(3))/3
    broken = sum(err(x==y==0,0) for x,y in product(range(3),repeat=2))/9
    assert 2*broken<joint
    print("dependent auxiliary",0,1,"dependent factors",joint,2*broken)


if __name__=="__main__":
    check()
    joint_probe()
    negatives()
