"""A product-state test where one collective register has n+1 basis states."""
import math
import numpy as np
from reversing_the_power_of_two_matched_memory_channels import products, marginal, power


alpha = .125
rho = products(1.)
a,b = marginal(rho,2)
I = np.eye(2)
P = np.array([[1.,-2.],[0.,-1.]])
H = np.array([[-1.,-1.],[-1.,1.]])/4
L = power(a,-.5)@H@power(a,-.5)
V = np.sqrt(np.trace(a@L@L))
M = np.linalg.norm(L,2)


def stack(seq):
    product = np.ones((1,1))
    for x in seq:
        product = np.kron(product,x)
    return product


def local(n,x,i):
    return stack(x if i==j else I for j in range(n))


def word(n,x):
    return stack(P if (x>>j)&1 else I for j in range(n))


def joint_column(n,used):
    assert 0<used<=n
    F = [np.sqrt(alpha/used)*local(n,P,j) for j in range(used)]
    F0 = power(np.eye(2**n)-sum(T.T@T for T in F),.5)
    return np.array([F0]+F)


def activity(n,X,assignment):
    # X consists of the stacked vectorizations of each contraction on the
    # canonically purified local marginal. Measure one commuting test per site.
    d = 2**n
    U = X.reshape(-1,d,d)
    result = np.zeros(n)
    for i in assignment:
        T = U.reshape(-1,2**i,2,d>>(i+1),2**i,2,d>>(i+1))
        old = np.linalg.norm(U.ravel())**2
        R = power(a,.5)
        U = np.einsum("labcdef,be,ij->laicdjf",T,R,R).reshape(-1,d,d)
        result[i] = old-np.linalg.norm(U.ravel())**2
    return result, np.linalg.norm(U.ravel())**2


def verify(n,k,perturb,seed):
    d = 2**n
    rng = np.random.default_rng(seed)
    C = joint_column(n,k)
    A = stack([a]*n)
    R = stack([power(a,.5)]*n)
    # Two different entangled priors with the same two auxiliary dimensions.
    def random(shape):
        return rng.normal(size=shape)+1j*rng.normal(size=shape)
    u = random((2,3))
    u /= np.linalg.norm(u)
    v = u+perturb*random((2,3))
    v /= np.linalg.norm(v)
    # Perturb the first isometry on its whole input, including the unused copies.
    J = random((d,d))
    s,Q = np.linalg.eigh(J+J.conj().T)
    B = C@((Q*np.exp(1j*perturb*s))@Q.conj().T)
    X = np.einsum("rc,jab->rcjab",u,B).reshape(-1,d,d)
    Y = np.einsum("rc,jab->rcjab",v,C).reshape(-1,d,d)
    for T in (X,Y):
        assert np.linalg.norm(np.einsum("mij,mik->jk",T.conj(),T)-np.eye(d))<1e-10
    # Actual input = uniform mixture of perfectly correlated label kets.
    kets = stack([np.array([[1.,1/math.sqrt(2)],[0.,1/math.sqrt(2)]])]*n)
    def eval_on(T):
        return np.einsum("ix,mij,jx->mx",kets,T,kets,optimize=True)
    samples,other = eval_on(X),eval_on(Y)
    raw = 2-2*np.vdot(samples,other).real/d
    independent = 2-2*np.vdot(samples.mean(1),other.mean(1)).real
    # At n=2 verify the overlaps through the full physical output isometries.
    if n==2:
        W = np.einsum("rsmij,uv->irmusjv",X.reshape(2,3,-1,d,d),np.eye(d))
        Yfull = np.einsum("ij,rsmuv->irmusjv",np.eye(d),Y.reshape(2,3,-1,d,d))
        delta = (W-Yfull).reshape(-1,d*d)
        real_kets = np.einsum("ix,jx->ijx",kets,kets).reshape(d*d,d)
        assert abs(np.linalg.norm(delta@real_kets)**2/d-raw)<1.e-10
        assert abs(np.linalg.norm(delta@np.kron(R,R))**2-independent)<1.e-10
    # The matched space here has the orthonormal basis of all P-words.
    basis = np.array([word(n,x)@R for x in range(d)]).reshape(d,-1)
    assert np.linalg.norm(basis@basis.T-np.eye(d))<1.e-11
    x = (X@R).reshape(-1,d*d)
    y = (Y@R).reshape(-1,d*d)
    coeff = (x+y)@basis.T/2
    matched = coeff@basis
    residue = np.linalg.norm(x-matched)**2+np.linalg.norm(y-matched)**2
    assert residue<=raw+1.e-10
    U = matched.reshape(-1,d,d)
    for order in (list(range(n)),list(reversed(range(n)))):
        z = activity(n,x,order)[0]+activity(n,y,order)[0]
        assert independent<=z.sum()+raw+1.e-10
        scale = z.sum()**2/np.dot(z,z)
        assert (1-1.e-9)<=scale<=n+1.e-9
        for w in (np.ones(n),np.eye(n)[k-1],z,rng.random(n)):
            S = sum(w[i]*local(n,L,i) for i in range(n))
            charge = np.einsum('rij,rik,kj->',U.conj(),U,S).real
            assert abs(np.trace(A@S@S)-V**2*np.dot(w,w))<1.e-9
            distributed = sum(w[i]*2*np.linalg.norm(coeff[:,[s for s in range(d)
                                 if (s>>i)&1]])**2 for i in range(n))
            assert abs(charge-distributed)<1.e-9
            # Replace H,J by H+3a, J-3b to exercise the scalar cancellation.
            noise = 3*w.sum()*np.eye(d)
            shift = np.einsum('rij,rik,kj->',U.conj(),U,S+noise).real
            shift -= np.einsum('rij,rik,kj->',U.conj(),U,noise).real
            assert abs(shift-charge)<1.e-10
            assert charge<=2*V*np.linalg.norm(w)*math.sqrt(raw)+M*w.sum()*raw+1.e-9
            assert np.dot(z,w)<=2*charge+2*w.max()*raw+1.e-9
        assert independent<=(4+4*V+4*M+2)*math.sqrt(raw*scale)
        if not perturb:
            assert scale<=k+1.e-10
            assert scale>=k*independent**2/(independent**2+(k-1)*raw**2)-1.e-10
            assert abs(independent-raw-2*alpha)<1.e-10
    return raw, independent, scale


def collective(n):
    # The same spectral law on both conditional kets, including the hidden label.
    G = P.T@P
    g,U = np.linalg.eigh(G)
    p = U[0,1]**2
    assert abs((U[:,1].sum())**2/2-p)<1.e-15
    # Normalize relative binomial weights at the mode so no factorials overflow.
    mode = math.floor((n+1)*p)
    weights = np.ones(n+1)
    j = np.arange(mode,0,-1,dtype=float)
    weights[:mode] = np.cumprod(j/(n-j+1)*(1-p)/p)[::-1]
    j = np.arange(mode+1,n+1,dtype=float)
    weights[mode+1:] = np.cumprod((n-j+1)/j*p/(1-p))
    weights /= weights.sum()
    values = np.sqrt(1-alpha*(g[0]+(g[1]-g[0])*np.arange(n+1)/n))
    raw = 2*np.dot(weights,(values-np.dot(weights,values))**2)
    return raw, raw+2*alpha


if __name__=="__main__":
    print("one site trace constants",V,M)
    for n in range(1,6):
        for k in sorted({1,n}):
            raw,d,scale = verify(n,k,0,72)
            assert np.allclose([raw,d],collective(k))
            print("dense",n,k,raw,d,scale)
            for t in (.0001,.02,.1):
                verify(n,k,t,n*100+k)
    for n in (8,64,1024,16384,1048576):
        raw,d = collective(n)
        ratio = d/math.sqrt(n*raw)
        print("collective",n,n+1,raw,d,ratio)
    assert abs(ratio-math.sqrt(2*(1-alpha)))<1.e-5
