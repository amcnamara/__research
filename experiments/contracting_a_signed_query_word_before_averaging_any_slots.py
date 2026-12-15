"""Nonuniform opposite histories. No slot assignments are used in the sign average."""
from itertools import product
from addressing_two_signed_arms_of_the_tripartite_shift import Shift
from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, slot
from math import comb, sqrt
import numpy as np


def adj(x):
    return x.conj().swapaxes(-1,-2)


def norm(x):
    return np.linalg.norm(x,ord=2)


def check():
    on = ((1,1),(2,2))
    off = ((1,3),(2,0),(3,1))
    def encode(z):
        a,b = z
        return ((16*a,2+16*a),(48-16*b,52-16*b),(4048,4043))
    def bits(z):
        return [int(q>>i&1) for row in encode(z) for q in row for i in range(12)]
    orders = list(product(on,off))+list(product(off,on))
    raw = np.array([bits(a)+bits(b) for a,b in orders])
    s0 = Shift(2,12,[0]*7+[1],2)
    # Read every stored offset of both trials at each history with different
    # neighbour values. Disabled offsets have the same residue mod five.
    seen = set()
    for i0 in range(12):
        js = [(i0+5*h)%12 for h in range(4)]
        file = [tuple(map(encode,orders[j])) for j in js]
        jobs = public_rows(s0,file,s0.history(i0%4))
        for t,trial in enumerate(jobs):
            public = {place:(b,c) for place,b,c in trial}
            for row,(h,a,u,k,i,digit) in s0.banks.items():
                value = raw[js[h],72*a+24*u+12*k+i]
                b = sum(2 if v>0 else -1 for v in row)
                loc = s0.n+slot(s0.n,row)
                assert public.get(loc,(1,b%5))==(int(value==digit),b%5)
                seen.add((js[h],h,t,loc))
        arm = int(js[i0%4]>=6)
        assert [b for b,_,_ in s0.receive(jobs,i0%4)]==[arm]*2
    assert len(seen)==12*2*len(s0.banks)
    y = np.repeat([1,-1],6)
    g = np.array([[4,3,2j],[4,4,-1]])
    s = sqrt(31+6*sqrt(22))
    block = np.kron(g,adj(g))/s**2
    blank = np.zeros_like(block)
    gamma = np.block([[blank,block],[adj(block),blank]])
    e,v = np.linalg.eigh(gamma)
    assert np.isclose(e[-1],1)
    v = v[:,-1]
    mu = abs(v)**2
    scale = s/sqrt(17)
    cases = [norm(gamma*(b[:,None]!=b[None,:])) for b in raw.T]
    assert abs(max(cases)-1/scale)<1e-12
    assert abs(mu@y)<1e-13 and np.allclose(gamma@(v*y),-v*y)
    l,_,rh = np.linalg.svd(g,full_matrices=False)
    joint = (abs(l[:,0])**2)[:,None]*(abs(rh[0])**2)[None,:]
    assert np.allclose(mu*2, np.r_[joint.ravel(),joint.T.ravel()])
    assert norm(gamma-gamma.T)>.1
    print("raw",len(seen),"A %.9f peak/min %.6f"%(scale,max(mu)/min(mu)))
    return raw,y,mu,gamma,v,scale


def read(raw,y,mu,gamma,v,scale):
    labels = np.array(list(product(range(len(y)),repeat=4)))
    law = mu[labels].prod(axis=1)
    signs = y[labels]
    bits = raw[:,[4,5,28,29,76,77,100,101]]
    rng = np.random.default_rng(61)
    def unitary():
        return np.linalg.qr(rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)))[0]
    psi = unitary()[:,1]
    vs = unitary()
    rho = (vs*np.array([.05,.15,.3,.5]))@adj(vs)
    U = np.broadcast_to(np.eye(4),(len(law),4,4))
    mask = signs.prod(axis=1)
    values = []
    for t in range(5):
        values.append(np.trace(rho@np.einsum('z,zij->ij',mask*law,U)))
        assert abs(values[t])<=comb(t,4)/scale**4+1e-13
        phase = 1-2*bits[labels, np.array([t,3+t,t+1,7-t])%8]
        U = unitary()@(phase[:,:,None]*U)
    assert abs(values[-1])>1e-6
    print("four odd %.9g %+.9gi"%(values[-1].real,values[-1].imag))
    obs,units = [],[]
    for i in range(4):
        phase = 1-2*bits[labels,(np.arange(4)+2*i)%8]
        R,V = unitary(),unitary()
        W = R@(phase[:,:,None]*V)
        D = (adj(R)*[1,1,-1,-1])@R
        obs.append((adj(W)*[1,1,-1,-1])@W)
        units.append((V,D))
    def score(word):
        H = np.broadcast_to(np.eye(4),obs[0].shape)
        s = law.copy()
        for i in word:
            H = H@obs[i]
            s *= signs[:,i]
        return np.trace(rho@np.einsum('z,zij->ij',s,H))
    a,b=score([0,1,0,2]),score([0,0,1,2])
    assert abs(a-b)>1.e-6
    print("repeated", *(f"{z.real:.10g}{z.imag:+.10g}j" for z in (a,b)))
    a,b = score([0,1,2]),score([0,2,1])
    assert abs(a-b)>1e-8
    # Use input-dependent, noncommuting memory for the success term,
    # and its one fixed average for the ordered exponential test.
    H = sum(signs[:,i,None,None]*X for i,X in enumerate(obs))
    val,vec = np.linalg.eigh(H)
    prob = np.exp(.6*val)
    prob /= prob.sum(axis=1)[:,None]
    average = np.einsum('z,zij->ij', law,(vec*prob[:,None,:])@adj(vec))
    m = np.linalg.eigvalsh(average)
    info = -m@np.log2(m)+law@np.sum(prob*np.log2(prob),axis=1)
    g = (law@np.sum(val*prob,axis=1))/4
    assert .1<g<.9 and info>0
    for tilt in (.05,.1,.5):
        exe = (vec*np.exp(tilt*val[:,None,:]))@adj(vec)
        spectral = np.trace(average@np.einsum('z,zij->ij',law,exe))
        assert abs(spectral.imag)<1e-12
        assert 4*g*tilt-np.log(spectral.real) < np.log(2)*info
        for angle in (.2,.7,1.4):
            z = tilt*np.exp(2*np.arcsinh(np.sinh(angle)/scale))
            assert spectral.real < (np.cosh(z)+np.exp(-angle)*np.sinh(z))**4
    print("conditional bias %.8f, retained bits %.8f"%(g,info))

    # If one primitive supplies a non-unary cross-file parity instead,
    # one call correlates with two signs.
    corr = mu @ (y[:,None]*(1-2*bits))
    assert max(abs(corr))**2>.001
    print("two signs in one extra primitive %.8f"%(max(abs(corr))**2))
    pure = np.outer(psi,psi.conj())
    rho = pure
    # Contract the two actual transformations of the length-four word.
    ind = (0,1,0,2)
    total = score(ind)
    w = v[labels].prod(axis=1)
    prod0 = w*signs[:,1]*signs[:,2]
    def act(R,x,i):
        data = np.moveaxis(x.reshape((len(y),)*4),i,0)
        result = (R@data.reshape(len(y),-1)).reshape(data.shape)
        return np.moveaxis(result,0,i).reshape(-1)
    def run(b,mode):
        e,F = np.linalg.eigh(gamma)
        L,H = [(F*np.exp(sign*b*e/2))@adj(F) for sign in (-1,1)]
        state = np.zeros((4,4,len(w)),complex)
        state[0]=np.outer(psi,w)
        output = 3 if mode=="raise" else 0
        def call(current,i):
            new = np.zeros_like(current)
            for u in range(4):
                Q = np.diag(1-2*bits[:,(u+2*i)%8])
                tag = {1:1,2:2}.get(u,0)
                if mode=="similar" and tag:
                    Q = L@Q@H
                    assert norm(Q)<=np.exp(np.arcsinh(np.sinh(b)/scale))+1e-12
                for z in range(output+1):
                    new[z,u]+=act(Q,current[z,u],u)
                    if tag and mode=="raise" and not tag&z:
                        delta = (gamma@Q-Q@gamma)*(b/2)
                        new[z+tag,u]+=act(delta,current[z,u],u)
            return new
        for i in reversed(ind):
            V,D=units[i]
            state = adj(V)@call(D@call(V@state,i),i)
        factor = b**2 if mode=="raise" else np.exp(2*b)
        return np.vdot(np.outer(psi,prod0),state[output])/factor
    for b in (.3,.9):
        for mode in ("similar","raise"):
            assert abs(run(b,mode)-total)<1e-12
    print("tilts checked twice, amplitude %.10g"%abs(total))


def exact_price():
    from fractions import Fraction as F
    # Signed fixed control from the original uniform 4-by-8 arm.
    a2 = F(392,81)
    u2 = F(25,144)/a2
    cap = F(35,24)
    assert (cap-1)**2 > 4*cap*u2
    m = F(49,50)/cap
    assert m==F(84,125) and a2<16
    assert (m-F(2,3))**2/(2*F(7,10))>F(1,50000)
    print("retained floor",1,"/",50000)


if __name__=='__main__':
    exact_price()
    read(*check())
