"""Two couplings on the same pair with identical local advice densities.

For every pair and both signs contract the question with the actual Bell pad.
Neither local observable refers to the true pair.
"""
from itertools import combinations
from math import sqrt, log2
import numpy as np
from a_signed_exchange_with_the_same_reduced_input import I, X, Y, Z, field, shift, adj


def tensor(factors):
    t = np.eye(1)
    for a in factors:
        t = np.kron(t,a)
    return t


def clifford(m):
    k = (m-1)//2
    out = [tensor([Z]*j+[f]+[I]*(k-1-j)) for j in range(k) for f in (X,Y)]
    out.append(tensor([Z]*k))
    for i,g in enumerate(out):
        for j,h in enumerate(out):
            assert np.allclose(g@h+h@g, (2 if i==j else 0)*np.eye(2**k))
    return np.array(out)


def laws(m, r):
    # t, U, v are the hidden difference, subset and reported guess.
    theta = r/m
    Q = theta*np.eye(m)+(1-theta)*(1-np.eye(m))/(m-1)
    bits = np.array([[t in u for t in range(m)]
                     for u in combinations(range(m),r)],float)
    free = np.repeat(Q[:,None,:],len(bits),axis=1)/len(bits)
    linked = np.where(bits.T[:,:,None],np.eye(m)[:,None,:],
                      (1-np.eye(m)[:,None,:])/(m-1))/len(bits)
    for a in (1,2):
        assert np.allclose(linked.sum(axis=a),free.sum(axis=a))
    assert np.allclose(linked.sum(axis=(1,2)),1)
    if 1<r<m:
        assert np.max(abs(linked-free))>1e-4
    return free,linked,bits,Q


def observables(weights, matrices):
    assert np.allclose(np.sum(weights**2,axis=1),1)
    obs = np.einsum('ut,tij->uij',weights,matrices)
    assert np.allclose(obs @ obs,np.eye(matrices.shape[1]))
    assert np.allclose(obs,obs.swapaxes(1,2).conj())
    return obs


def principal(U,i,j,n):
    ind = np.r_[i*n:(i+1)*n,j*n:(j+1)*n]
    return U[:,ind,:][:,:,ind]


def scores(d, G, left, right):
    n = len(G[0])
    m = d-1
    H = field(d)
    pay = np.zeros((m,len(left),len(right)))
    for i,j in combinations(range(d),2):
        t = (i^j)-1
        # Give a maximally entangled pair with the required eigenvalue.
        W = (G[(t+1)%m] if H[i,j]<0 else np.eye(n))/sqrt(n)
        assert np.allclose(W @ adj(W),np.eye(n)/n)
        assert np.allclose(adj(W) @ W,np.eye(n)/n)
        assert np.allclose(G[t] @ W @ G[t],H[i,j]*W)
        # Compression to the two occupied indices for contracting kets only.
        A = principal(left,i,j,n)
        B = principal(right,i,j,n)
        for sign in (-1,1):
            psi = np.kron(np.array([[0,1],[sign*H[i,j],0]])/sqrt(2),W)
            assert np.isclose(np.linalg.norm(psi),1)
            after = adj(psi) @ A @ psi
            values = np.einsum('uab,vab->uv',after,B)
            assert np.max(np.abs(values.imag))<1.e-13
            pay[t] += sign*values.real/d
    return pay


def check(d):
    m = d-1
    G = clifford(m)
    U = np.array([np.kron(shift(d,t+1),g) for t,g in enumerate(G)])
    V = U.transpose(0,2,1)
    for r in range(1,m+1):
        free, linked, tags, Q = laws(m,r)
        q = Q[0]@Q[0]
        alice = np.full_like(tags,1/sqrt(m))
        bob = Q.T/sqrt(q)
        vals = []
        for a,b in ((alice,bob),(tags/sqrt(r),np.eye(m))):
            pay = scores(d,G,observables(a,U),observables(b,V))
            assert np.allclose(pay,np.einsum('ut,vt->tuv',a,b))
            vals.append([np.sum(law*pay)/m for law in (free,linked)])
        fixed,coupled = vals[0][0],vals[1][1]
        assert abs(fixed-sqrt(q/m))<1e-12
        assert abs(coupled-sqrt(r)/m)<1e-12
        assert abs(vals[0][1]-fixed)<1e-12 and vals[1][0]<=fixed+1e-12
        if 1<r<m:
            assert fixed<coupled-1e-4
        chi = log2(m)+sum(p*log2(p) for p in Q[0] if p)
        print('d',d,'r',r,'chi %.9f fixed %.9f coupled %.9f' %
              (chi,fixed,coupled))


def multiply(a,b,q):
    modulus = {2:3,4:7,8:11}[q]
    result = 0
    while b:
        if b&1:
            result ^= a
        a <<= 1
        if a&q:
            a ^= modulus
        b >>= 1
    return result


def lines(q):
    d = q*q
    m, r = d-1, q-1
    H = field(d)
    # Include the vertical line. The first coordinate indexes all other lines.
    pools = [[q*x+multiply(x,a,q) for x in range(q)] for a in range(q)]
    pools.append(list(range(q)))
    assert sorted(t for x in pools for t in x[1:]) == list(range(1,d))
    C = np.ones((1,1))
    while len(C)<q:
        C = np.block([[C, C],[-C.T,C.T]])
    C = 1j*(C-np.eye(q))/sqrt(r)
    left = []
    for pool in pools:
        x = np.asarray(pool)
        assert set(np.bitwise_xor.outer(x,x).ravel()) == set(pool)
        A = np.zeros((d,d),complex)
        available = set(range(d))
        while available:
            coset = x ^ min(available)
            A[np.ix_(coset,coset)] = C
            available.difference_update(coset)
        assert np.allclose(A, adj(A)) and np.allclose(A@A,np.eye(d))
        left.append(A)
    right = []
    for t in range(1,d):
        u, = [u for u,h in enumerate(pools) if t in h]
        B = shift(d,t)*H*left[u]*sqrt(r)
        assert np.allclose(B,adj(B)) and np.allclose(B@B,np.eye(d))
        right.append(B)
    # t indexes the true difference. Both laws have the same tags at each t.
    U = np.asarray([[t in h for h in pools] for t in range(1,d)])
    law = np.where(U[:,:,None],np.eye(m)[:,None,:],
                   (1-np.eye(m)[:,None,:])/(m-1))/(q+1)
    parallel = np.repeat(law.sum(axis=1)[:,None,:]/(q+1),q+1,axis=1)
    for k in (1,2):
        assert np.allclose(law.sum(axis=k),parallel.sum(axis=k))
    # Take both orientations by contracting off-diagonal amplitudes.
    i,j = np.where(H!=0)
    i,j = i[i!=j], j[i!=j]
    left = np.asarray(left)[:,i,j].T
    right = np.asarray(right)[:,j,i].T
    score = H[i,j,None,None]*left[:,:,None]*right[:,None,:]
    t = (i^j)-1
    beta, cross = [np.einsum('pij,pij->',p[t],score)/(d*m)
                   for p in (law,parallel)]
    assert abs(beta-sqrt(r)/m)<1e-10
    theta = r/m
    cap = sqrt((theta**2+(1-theta)**2/(m-1))/m)
    assert abs(cross)<cap and cap<=beta.real+1e-12
    print('line',q,'ordered',d*m,'fixed cap %.10f linked %.10f fixed replay %.10f'
          %(cap,beta.real,cross.real))


if __name__ == '__main__':
    check(4)
    check(8)
    for q in (2,4,8):
        lines(q)
