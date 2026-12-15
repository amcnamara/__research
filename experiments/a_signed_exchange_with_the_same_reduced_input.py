"""Independent phase and leakage tests. All local labels start at zero."""
from itertools import combinations
from math import log2, sqrt
import numpy as np


def adj(a):
    return a.conj().T


def field(d):
    return np.array([[(-1)**((i & j).bit_count()) for j in range(d)]
                     for i in range(d)])


def shift(d, t):
    q = np.arange(d)
    return np.eye(d)[q ^ t]


def reference(d):
    # The first local operation leaves both the marginal seen by the parties
    # and the marginal seen by the referee unchanged. Keep the sign observable.
    H = field(d)
    pairs = list(combinations(range(d), 2))
    p = np.zeros((d*d, 2*len(pairs)))
    for k, (i, j) in enumerate(pairs):
        p[d*i+j, 2*k:2*k+2] = 1
        p[d*j+i, 2*k:2*k+2] = H[i, j]*np.array([1, -1])
    p /= np.linalg.norm(p)
    target = np.tile([1, -1], len(pairs))
    z = np.diag([(-1)**i for i in range(d)])
    q = np.kron(z, np.eye(d)) @ p
    assert np.allclose(q @ adj(q), p @ adj(p))
    assert np.allclose(adj(q) @ q, adj(p) @ p)
    X = shift(d, 1)
    answer = np.kron(X * H, X)
    out = [np.vdot(t*target, answer @ t) for t in (p, q)]
    assert np.allclose(out, [1/(d-1), -1/(d-1)])
    # Steer by a real Hadamard measurement, with *all* outcomes.
    S = H-np.diag(np.diag(H))
    cap = sum(np.linalg.svd(S, compute_uv=False))/(d*(d-1))
    sign = []
    for w in H/sqrt(d):
        block = np.kron(w[None, :], np.eye(d)) @ p
        ev, V = np.linalg.eigh((block*target) @ adj(block))
        sign.append(V @ np.diag(np.sign(ev)) @ adj(V))
    scores = []
    for t in (p, q):
        v = 0
        for O, w in zip(sign, H/sqrt(d)):
            block = np.kron(w[None, :], np.eye(d)) @ t
            v += np.vdot(block*target, O @ block)
        scores.append(v)
    assert abs(scores[0]-cap) < 1e-12
    print('d',d,'fixed referee',out,'one-way',scores)


I = np.eye(2)
X = shift(2, 1)
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1., -1.])
axes = [X, Y, Z]


def bell(t, sign):
    u = I if sign > 0 else axes[(t+1) % 3]
    return u.ravel()/sqrt(2)


def herm(a, f):
    v, w = np.linalg.eigh((a+adj(a))/2)
    assert min(v) > -1e-9
    return (w*f(np.maximum(v, 0))) @ adj(w)


def psd(a):
    assert np.linalg.norm(a-adj(a)) < 1e-9
    assert min(np.linalg.eigvalsh(a)) > -1.e-8


def prepare(delta):
    H = field(4)
    axes2 = [np.cos(t*2*np.pi/3)*X+np.sin(t*2*np.pi/3)*Z for t in range(3)]
    A = sum(np.kron(shift(4,t+1),g) for t,g in enumerate(axes))/sqrt(3)
    B = sum(np.kron(shift(4,t+1),np.kron(g.T,(I+axes2[t])/2))
            for t,g in enumerate(axes))
    B /= np.linalg.norm(B, 2)
    states = {}
    for i, j in combinations(range(4),2):
        t = (i ^ j)-1
        v = bell(t,H[i,j])
        rho = np.kron(np.outer(v, v.conj()), (I+delta*axes2[t])/2)
        a = np.trace(rho.reshape(2,4,2,4), axis1=1, axis2=3)
        b = np.trace(rho.reshape(2,4,2,4), axis1=0, axis2=2)
        assert np.allclose(a, I/2)
        assert np.allclose(b, np.kron(I/2,(I+delta*axes2[t])/2))
        states[i,j] = states[j,i] = (rho, a, b)
    return A, B, states


def transfers(a, b, theta):
    # One common isometry exp(i theta U x V) with two product factors.
    gen = np.random.default_rng(1632)
    def unit(d):
        x = gen.normal(size=(d,d))+1j*gen.normal(size=(d,d))
        values, cols = np.linalg.eigh(x+adj(x))
        return (cols*np.sign(values)) @ adj(cols)
    terms = [(np.cos(theta),np.eye(len(a)),np.eye(len(b))),
             (1j*np.sin(theta),unit(len(a)),unit(len(b)))]
    T = sum(s*np.kron(u,v) for s,u,v in terms)
    amp = sum(abs(s) for s,_,_ in terms)
    W = adj(T) @ np.kron(a,b) @ T
    assert np.allclose(adj(T)@T, np.eye(len(W)))
    blocks = W.reshape(4,2,4,4,4,2,4,4)
    # Uniform row costs for either orientation calculated before conditioning.
    def rows(i, j, alice):
        h, op, e = (1,a,2) if alice else (2,b,4)
        r = np.zeros((e,e),complex)
        for s in terms:
            for t in terms:
                m = (adj(s[h]) @ op @ t[h]).reshape(4,e,4,e)[i,:,j,:]
                r += abs(s[0]*t[0])*m @ adj(m)
        return r*amp**2
    costs = [{(i,j):rows(i,j,k==0) for i in range(4) for j in range(4)}
             for k in range(2)]
    for c,d in zip(costs,(2,4)):
        for i in range(4):
            psd(amp**4*np.eye(d)-sum(c[i,j] for j in range(4)))
    return blocks, costs, amp**4


def hostile(theta, delta):
    A,B,data = prepare(delta)
    P,cost,fee = transfers(A,B,theta)
    H = field(4)
    eps = 0.
    # Fixed reference test and full off-diagonal response blocks.
    beta = 0.
    dense = 0.
    for (i,j),(r,_,_) in data.items():
        R = P[i,:,j,:,j,:,i,:].reshape(8,8)
        beta += H[i,j]*np.trace(r@R)/12
        if i<j:
            for s in [-1,1]:
                y = np.zeros((4,2,4,4,8))
                y[i,:,j,:] = np.eye(8).reshape(2,4,8)/sqrt(2)
                y[j,:,i,:] = s*H[i,j]*y[i,:,j,:]
                y = y.reshape(128,8)
                dense += s*np.trace((adj(y)@P.reshape(128,128)@y)@r)/12
    assert abs(beta-dense)<1e-12 and abs(beta.imag)<1.e-12
    for side in (0,1):
        def lift(x):
            return np.kron(np.eye(2),x) if side else np.kron(x,np.eye(4))
        for a in (.25, .375, .5):
            for lam in (.01, .5, 2):
                actual = bound = comp = 0
                for (i,j),row in data.items():
                    X0 = cost[side][i,j]
                    rho = row[side+1]
                    bar = sum(data[i,k][side+1] for k in range(4) if i!=k)/3
                    ref = P[i,:,j,:,j,:,i,:].reshape(8,8)
                    R = adj(ref) if side else ref
                    G = R @ adj(R)
                    psd(lift(X0)-G)
                    eps = max(eps,np.linalg.norm(G@lift(X0)-lift(X0)@G))
                    F = herm(X0, lambda x:(x/(lam+x))**a)
                    left = herm(G,np.sqrt)
                    psd((1+lam)**a*lift(F)-left)
                    actual += np.trace(row[0]@left).real/12
                    bound += np.trace(rho@F).real/12
                    comp += np.trace(bar@herm(F,lambda x:x**(1/a))).real/12
                assert abs(beta)<=actual+1.e-9 and actual<=(1+lam)**a*bound+1.e-9
                assert lam*comp<=fee/3+1.e-9
    print('phase',theta,'delta',delta,'bias %.10f commutator %.8f'%(beta.real,eps))
    return beta.real, eps


if __name__ == '__main__':
    for d in (4,8,16):
        reference(d)
    for theta in (0., .25, .65):
        for delta in (0., .125, .75):
            value, comm = hostile(theta, delta)
            if theta == 0:
                assert abs(value-(1+delta)/(3*sqrt(3))) < 1.e-12
                if delta == .75:
                    assert value > 1/3
            else:
                assert comm > .04
