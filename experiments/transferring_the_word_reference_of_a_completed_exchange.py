"""Cost of a reference helper after the actual controlled exchange.

The payload, word and tag are reduced separately only after verifying
the orientation flags and the phase of the full support projector.
"""
from math import log2, sqrt
from itertools import product
import numpy as np
from decoding_five_actions_with_a_single_quantum_flag import analyze, states
from symmetric_prefixes_and_the_omitted_cubic_parity import C, ent, field
from two_endpoint_recoveries_with_one_shared_masked_bit import cubic

K = 32
tol = 2.e-10


def close(x, y):
    assert np.max(abs(np.asarray(x)-y)) < tol


def adj(x):
    return np.swapaxes(x.conj(), -1, -2)


def sender_code(n, d):
    """One isometry from the n reference labels to message d, residual t."""
    t = max(d,(n+d-1)//d)
    W = np.zeros((n,d,t), dtype=complex)
    for y in range(n):
        for j in range(d):
            W[y,j,(j+y//d) % t] = np.exp(2j*np.pi*y*j/d)/sqrt(d)
    close(W.reshape(n,-1) @ adj(W.reshape(n,-1)), np.eye(n))
    close(W @ adj(W), np.eye(d)/d)
    return W


def pgm(W, signs, direct=False):
    n,d,t = W.shape
    # The accessible rows are (word, message), the columns are retained.
    v = (signs[:,:,None,None]*W[None]/sqrt(n)).reshape(n,n*d,t)
    close(signs@signs.T/n,np.eye(n))
    col = v.transpose(1,0,2).reshape(n*d,n*t)
    if direct:
        close(col@adj(col),np.eye(n*d)/d)
    gram = adj(col)@col
    score = d*(abs(gram.reshape(n,t,n,t))**2).sum(axis=(1,3))
    close(score.sum(axis=1), 1.)
    return v,score


def compressed():
    analyze(states(.5,0.,0.), "decoded comparison")
    for d in (3,4,5,6):
        W = sender_code(K,d)
        v,s = pgm(W,C,True)
        close(s.diagonal(),s[0,0])
        print("Independent erasure, sent/kept",d,W.shape[-1],"active success",s[0,0])
        if d == 6:
            close(s,np.eye(K))
            # Born-averaged entropy summands of a single send.
            hs = np.array([ent(np.linalg.eigvalsh(adj(x)@x)) for x in v])
            close(hs,log2(d))
            HMB = (hs.mean()+5+hs[0])/2 - 5
            HMF = 5-hs[0]
            close((HMB+HMF)/2,1.25)


def endpoint():
    # Rows (ta,tb,pa,pb), columns the four corresponding reference coordinates.
    sign = np.diag([1.,-1.,-1.,1.])
    swap = np.eye(16).reshape(4,4,4,4).transpose(1,0,2,3).reshape(16,16)
    G = np.kron(sign,swap)
    for U,S in product((-1,1),repeat=2):
        phi = (np.eye(64)+U*S*G)/sqrt(128)
        close(phi@phi.T,(np.eye(64)+U*S*G)/64)
        close(U*G@phi,S*phi)
        # Each of the two local (tag,tag reference) Bell tests reads i.
        z = phi.reshape(2,2,4,4,2,2,4,4).transpose(0,4,1,5,2,3,6,7)
        Z = np.array([[1,0,0,1],[1,0,0,-1]])/sqrt(2)
        ch = np.einsum("ij,kl,jlrs->ikrs",Z,Z,z.reshape(4,4,16,16))
        close(ch[0,0],np.eye(16)/sqrt(32))
        close(ch[1,1],U*S*swap/sqrt(32))
        close(ch[1,0],0.)
        close(ch[0,1],0.)
        for i in range(2):
            w = sqrt(2)*ch[i,i].reshape(4,4,4,4).transpose(0,2,1,3).reshape(16,16)
            for density in (w@w.T,w.T@w):
                pure = np.outer(np.eye(4).ravel(),np.eye(4).ravel())/4
                close(density,np.eye(16)/16 if i else pure)
                if i:
                    close(np.linalg.eigvalsh(16*density-pure),[0.]+[1.]*15)


def phases():
    f = np.array([cubic(i) for i in range(4096)]).reshape(64,64).T
    cross = field()
    X = np.arange(64)//2
    Y = 2**np.arange(5) @ cross[2**np.arange(1,6)]
    close(C[X[:,None], Y[None,:]],1-2*cross)
    assert np.array_equal(np.bincount(Y),[2]*K)
    S = 1-2*f
    # Keep the local factors of the literal cubic, in both directions.
    close(S, S[:,0,None] * S[None,0,:] * S[0,0] * C[X[:,None],Y])
    for receive, actions, left, right in (("R",Y,S[:,0],S[0,:]*S[0,0]),
                                          ("L",X,S[0,:],S[:,0]*S[0,0])):
        for z in range(2):
            order = [np.flatnonzero(actions==j)[z] for j in range(K)]
            other = X if receive=="R" else Y
            matrix = S if receive=="R" else S.T
            close(matrix[:,order],left[:,None]*right[order]*C[other])
            for h in range(2):
                # Group the 32 active x and all 32 translations of the idle state.
                tag = np.array([1,-1])
                active = np.kron(tag**(1-h), C*right[order])
                idle = np.kron(tag**h, C)
                for j in range(K):
                    shift = np.tile(C[j],2)
                    pi = j ^ np.arange(K)
                    close(active*shift,active[pi])
                    close(idle*shift,idle[pi])
                yield receive,z,h,np.vstack((active,idle))


def real():
    actual_weights = np.r_[np.full(K,.5/K),.5,np.zeros(K-1)]
    close(ent(actual_weights),3.5)
    for side,z,h,signs in phases():
        W = sender_code(64,8)
        v,s = pgm(W,signs,True)
        close(s,np.eye(64))
        weights = actual_weights@s
        assert abs(weights[K]-.5)<tol
        for x in range(K):
            # The physical word and tag marginal alone know no label.
            close((v[x].reshape(64,-1)@adj(v[x].reshape(64,-1))),np.eye(64)/64)
        # Entropy of the received state on the actual 33 supported records,
        # via the nonzero singular values. All other coordinates are kept.
        comp = (v[:33]*np.sqrt(actual_weights[:33,None,None]))
        col = comp.transpose(1,0,2).reshape(64*8,-1)
        after = ent(np.linalg.eigvalsh(adj(col)@col))
        residual = adj(W.reshape(64*8,8))@W.reshape(64*8,8)/64
        kept = ent(np.linalg.eigvalsh(residual))
        half = (after-6+6-kept)/2
        close([after, kept, half],[6.5,3.,1.75])
        print("True receiver",side,"spare",z,"activation",h,"H(BM)",after,"half",half)
        if z==h==0:
            for d in (6,7):
                w = sender_code(64,d)
                _, test = pgm(w,signs,True)
                print("translated PGM",d,test.diagonal().mean(),"cap",d*d/64)
                assert test.diagonal().mean() <= d*d/64+tol


def feedback():
    # The physical tag, rephased by h, now has Bell phase i xor h
    # against the untouched tag reference. The helper holds the two halves.
    f = sender_code(33,6).reshape(33,36)
    p = np.r_[np.full(K,.5/K),.5]
    value_density = adj(f)@(p[:,None]*f)
    close(f@adj(f),np.eye(33))
    close(ent(np.linalg.eigvalsh(value_density)),3.5)
    before = value_density.reshape(6,6,6,6).trace(axis1=0,axis2=2)
    close(before,np.eye(6)/6)
    tags = np.array([[1,0,0,1],[1,0,0,-1]])/sqrt(2)
    tag_mean = tags.T@tags/2
    close(ent(np.linalg.eigvalsh(tag_mean)),1.)
    close(ent(np.linalg.eigvalsh(tag_mean.reshape(2,2,2,2).trace(axis1=0,axis2=2))),1.)
    copies = 0
    for side,z,h,signs in phases():
        for a in range(2):
            i = a ^ h
            flip = np.kron(np.diag([1,(-1)**h]),np.eye(2))
            close(tags@flip@tags[i],np.eye(2)[a])
        # D is the receiver's local cubic sign, on the selected value
        # of the spare coordinate. The unused pad gives only a global sign.
        D = signs[0,:K]
        # Axes x, Fourier label j at helper, y at receiver.
        raw = signs[:K,None,:K]*C[None,:,:K]/K
        close(np.sum(abs(raw)**2,axis=2),np.ones((K,K))/K)
        decode = ((raw*D) @ C)/sqrt(K)
        good = (np.arange(K)[:,None]^np.arange(K))
        close(abs(decode)**2,np.eye(K)[good]/K)
        # The helper label, conditioned on the physical word, carries
        # H(J|B)=3.5 bits. Given the exterior and B all j are identified.
        close(np.einsum("xjy,xjz->jyz",raw,raw),np.eye(K)[None]/K)
        for x in range(K):
            close(raw[x]@raw[x].T, np.eye(K)/K)
        copies += K*K
    print("Feedback Fourier words",copies,"half prices 0.5 back and 1.75 forward, dimension 6")


if __name__ == "__main__":
    compressed()
    endpoint()
    real()
    feedback()
