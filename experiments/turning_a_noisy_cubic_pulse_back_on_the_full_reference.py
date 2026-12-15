"""Reverse a real pulse circuit including an entangling change of reference basis."""
import numpy as np
from math import pi
from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden


def entropy(t, axes):
    p = tuple(axes) + tuple(j for j in range(t.ndim) if j not in axes)
    m = t.transpose(p).reshape(int(np.prod([t.shape[j] for j in axes])), -1)
    if len(m) > m.shape[1]:
        m = m.T
    w = np.linalg.eigvalsh(m @ m.conj().T)
    w = w[w>1e-13]
    return -w @ np.log2(w)


def charge(t, to):
    H = lambda *s: entropy(t,s)
    actual = H(1,to)+H(to,3,4)-H(to)-H(1,to,3,4)
    pure = H(0,1)+H(1,2)-H(0)-H(2)
    assert abs(actual-pure)<2.e-11
    return actual


def flow(t):
    return entropy(t,[3])+entropy(t,[2,4])-entropy(t,[2,3,4])


def trial(S, q, angle, W, k=2):
    # A = (word bit, pad, tag, coin), three-valued pulse M, B, R_A, R_B.
    t = np.zeros((16,3,2,16),complex)
    X, P, Z = np.arange(8)//4, np.arange(8)//2%2, np.arange(8)%2
    Y = (-1)**(P^Z)
    true = np.stack([S[X+2*v] for v in range(2)], axis=-1)
    for j, values in enumerate(true):
        for v, sign in enumerate(values):
            prob = (1-q if sign == Y[j] else q)/8
            t[2*j,0,v] = np.sqrt(prob)*W[:,2*j+v]
    t = t.reshape(16,3,2,8,2)
    start = t.copy()
    c, s = np.cos(pi/(2*k)), np.sin(pi/(2*k))
    rotation = np.kron(np.eye(8),np.array([[c,-s],[s,c]]))
    perm = np.tile(np.arange(3),(16,1))
    for j,u in enumerate(X):
        perm[2*j+1,(0,1+u)] = [1+u,0]
    load = lambda p: p[np.arange(16)[:,None],perm]
    coin = np.ones(16)
    coin[1::2] = -Y
    bob = np.ones((3,2),complex)
    bob[1:] = S.reshape(2,2).T
    bob[2,1] *= np.exp(1j*angle)
    turn = lambda U,t: (U@t.reshape(16,-1)).reshape(t.shape)
    fees = []
    active = []
    for _ in range(k):
        t = load(turn(rotation,t))
        active.append(np.linalg.norm(t[:,1:])**2)
        fees.append(charge(t,2))
        t *= bob[None,:,:,None,None]
        fees.append(charge(t,0))
        t = coin[:,None,None,None,None]*load(t)
    # The sign is applied before uncomputation, with no postselection.
    sign = np.kron(Y,[1,-1])
    t *= sign[:,None,None,None,None]
    for _ in range(k):
        t = load(coin[:,None,None,None,None]*t)
        fees.append(charge(t,2))
        t *= bob.conj()[None,:,:,None,None]
        fees.append(charge(t,0))
        t = turn(rotation.T,load(t))
    target = (W*true.ravel())@W.conj().T
    ideal = (start.reshape(-1,16)@target.T).reshape(t.shape)
    bad = (start.reshape(-1,16)*true.ravel()).reshape(t.shape)
    assert abs(np.linalg.norm(t)-1)<1.e-12
    if not angle:
        assert np.linalg.norm(t-ideal)<1.e-11
        assert np.allclose(fees,fees[::-1],atol=1.e-11,rtol=0)
        assert sum(fees)/2+1.e-10 >= flow(t)-flow(start)
        assert np.allclose(active,[(1-q)*(j%2)*s*s+q*np.sin(j*pi/(2*k))**2
                                  for j in range(1,k+1)])
    return np.array(fees), np.array([flow(start),flow(t),np.linalg.norm(t-bad),
                                     np.linalg.norm(t-ideal)])


def binary(p):
    return sum(-v*np.log2(v) for v in (p,1-p) if v>0)


def tagged(S, p, receiver_copy):
    # Mode 0 knows the answer, mode 1 sends a copy of the prefix.
    # Alice and the full reference each retain the mode, u, pad and tag.
    t = np.zeros((16,3,4,16,2),complex)
    for mark,u,pad,tag,v in np.ndindex(2,2,2,2,2):
        weight = p/16 if mark else (1-p)/8*((-1)**(pad^tag)==S[2*v+u])
        a = 8*mark+4*u+2*pad+tag
        t[a,mark*(1+u),2*mark*receiver_copy+v,a,v] = np.sqrt(weight)
    fee = charge(t,2)/2
    assert abs(fee-(p+(not receiver_copy)*binary(p))/2)<2.e-11
    return fee


if __name__ == "__main__":
    z = np.random.default_rng(1679).normal(size=(2,16,16))
    W = np.linalg.qr(z[0]+1j*z[1])[0]
    S = hidden(3)[0][:,::2]
    for q in (.5,1/16,2.**-14):
        print("mode",q,binary(q),[np.mean([tagged(s,binary(q),flag) for s in S]).item()
                                  for flag in (True,False)])
        for err in (0.,.13):
            for w in (np.eye(16),W):
                test = [trial(s,q,err,w) for s in S]
                f = np.array([x for x,_ in test])
                h = np.mean([t for _,t in test],axis=0)
                if w is W:
                    assert np.max(abs(base-f))<1.e-11
                    assert h[2]>1
                else:
                    base = f
                diff = np.max(abs(f-f[:,::-1]))
                if err:
                    assert diff>1.e-4 and h[3]>1.e-2
                print(q,err,int(w is W), h.round(6), round(float(diff),8))

    # Test the parent's actual integer schedule, including many mostly blank sends.
    for q in (1/16, 2.**-14):
        k = 2*int(np.ceil(.5/np.sqrt(q)))
        fees,_ = trial(S[-1],q,0,W,k=k)
        t = np.arange(1,k+1)
        theta = pi/(2*k)
        p = (1-q)*(t%2)*np.sin(theta)**2+q*np.sin(t*theta)**2
        cap = np.array([binary(x)+x for x in p])
        assert np.all(fees[:2*k]/2 < cap.repeat(2)+1.e-10)
        print("single mask",q,k,round(sum(fees[:2*k])/2,9),round(2*sum(cap),9))
