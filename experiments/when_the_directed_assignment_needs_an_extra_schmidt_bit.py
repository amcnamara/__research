"""Physical checks at a fixed Schmidt rank and with one extra shared flag."""
from math import sqrt

import numpy as np

from joint_dual_prices_for_two_triangles_and_a_transposition import check

b = sqrt(3)/2
limit = 25*sqrt(3)/48
cycles = ((2,6,3),(0,7,1),(4,5))
P = np.zeros((8,8))
for loop in cycles:
    P[np.roll(loop,-1),loop] = 1
E = np.zeros((8,8),dtype=complex)
for i,(k,r) in enumerate([(0,0),(1,0),(2,0),(0,1),(1,1),(0,2),(1,2),(2,1)]):
    loop = list(cycles[k])
    E[loop,i] = np.exp(-2j*np.pi*r*np.arange(len(loop))/len(loop))/sqrt(len(loop))
lam = np.diag(E.conj().T@P@E)
assert np.allclose(E.conj().T@E,np.eye(8)) and np.allclose(P@E,E*lam)
chord = (1-np.outer(lam.conj(),lam))/2


def original(u,A,B):
    # Independent input matrices in frequency and physical order. Each
    # coefficient matrix has row (prior, Alice), column (prior, Bob).
    d = len(u)
    assert abs(u@u-1)<1.e-12
    for T in (A,B):
        assert np.max(abs(T-T.conj().T))<1.e-12
        assert np.max(abs(np.linalg.eigvalsh(T)))<1+1.e-12
    H = np.kron(np.eye(d),E)
    left = H@A@H.conj().T
    right = H.conj()@B@H.T
    def corr(Q):
        state = np.kron(np.diag(u),Q/sqrt(8))
        result = left@state@right.T
        return np.vdot(state,result)
    played = (corr(np.eye(8))-corr(P))/2
    M = np.einsum('k,l,kilj,kilj->ij',u,u,A.reshape(d,8,d,8),B.reshape(d,8,d,8))
    assert abs(played-(M*chord).sum()/8)<1.e-11
    assert np.sum(abs(M))<=8+1.e-11
    return played.real,M


def controls():
    A = np.eye(16)
    i,j = 7,8
    A[[i,j]] = A[[j,i]]
    # Local swap on the +1,-1 sector only.
    val,M = original(np.array([2.,1.])/sqrt(5),A,A)
    assert abs(abs(M[0]).sum()-1.2)<1.e-12 and abs(val-.1)<1.e-12
    print("compressed swap",round(abs(M[0]).sum(),6),"bias",round(val,6))
    rng = np.random.default_rng(1761)
    n = 0
    for t in ((2,1),(2,2,1),(5,5,4,2),(7,6,6,5,0),(6,4,3,1,0)):
        u = np.array(t,dtype=float)
        u /= np.linalg.norm(u)
        bound = check(t)[2]
        d = len(u)
        def contraction(k):
            shape = (8*d+k,)*2
            V,_ = np.linalg.qr(rng.normal(size=shape)+1j*rng.normal(size=shape))
            Q = V[:8*d]
            return (Q*rng.choice([-1,1],size=shape[0]))@Q.conj().T
        for k in range(6):
            A = contraction(k)
            B = contraction(2*k)
            trial,_ = original(u,A,B)
            assert abs(trial)<=bound+1.e-12
            # The compression of the padded sign really can be nonunitary.
            if k:
                assert np.linalg.norm(A@A-np.eye(len(A)))>.05
            n += 1
    print("unrestricted blocks with independent local padding",n)


def direction(u,exact):
    d = len(u)
    perm = np.full(8*d,-1,dtype=int)
    for k in range(d):
        l = 8*k+7
        r = 8*(k//3)+(k%3)
        perm[l],perm[r]=r,l
    # Group the residual slots by layer at a full tree and by individual
    # label otherwise. Equal-amplitude shifts preserve all residual mass.
    groups = {}
    for i in np.flatnonzero(perm<0):
        k,j = divmod(int(i),8)
        level,top = 0,1
        while k>=top:
            level,top = level+1,3*top
        groups.setdefault(level if exact else k,[]).append((j,k))
    for G in groups.values():
        G.sort()
        assert max(u[k] for j,k in G)-min(u[k] for j,k in G)<1.e-11
        for l,(j,k) in enumerate(G):
            i,m = G[(l+len(G)//2)%len(G)]
            assert abs(abs(chord[j,i])-b)<1.e-12
            perm[8*k+j] = 8*m+i
    idx = np.arange(8*d)
    assert np.array_equal(np.sort(perm),idx)
    assert np.array_equal(perm[perm],idx)==exact
    X = np.zeros((8*d,8*d),complex)
    Y = X.copy()
    C = chord[idx%8,perm%8]
    X[idx,perm] = np.conj(C)/abs(C)
    Y[idx,perm] = 1
    assert np.allclose(X@X.conj().T,np.eye(len(X)))
    if exact:
        return original(u,X,Y)[0]
    def lift(T):
        O = np.zeros_like(T)
        return np.block([[O,T],[T.conj().T,O]])
    return original(np.tile(u,2)/sqrt(2),lift(X),lift(Y))[0]


def optimal(d):
    parent = np.arange(d)//3
    L = np.eye(d)-b*np.eye(d)[parent]
    cost,U = np.linalg.eigh(L.T@L)
    u = np.abs(U[:,0])
    v = u-b*u[parent]
    assert min(v)>0 and max(np.diff(u),default=0)<1.e-11
    assert max(np.diff(v),default=0)<1.e-11
    assert np.linalg.norm(L.T@v-cost[0]*u)<1.e-11
    full = d in (1,3,9,27)
    goal = limit-cost[0]/(8*b)
    achieved = direction(u,full)
    assert abs(achieved-goal)<1.e-11
    if not full:
        # S consists of all words with first branch at vertex 2 (index 1).
        S = np.zeros(d,bool)
        S[1] = True
        for i in range(2,d):
            S[i] = S[parent[i]]
        odd = 7*S.sum()+S[parent].sum()
        assert odd==8*S.sum()-1 and odd%2==1
        assert np.min(abs(u[S,None]-u[None,~S]))>1.e-9
    else:
        odd = None
    print("tree",d,"block",odd,"rank used",d if full else 2*d,"bias %.10f"%achieved)


if __name__=="__main__":
    controls()
    for d in [1,2,3,4,5,6,7,8,9,10,13,17,26,27]:
        optimal(d)
