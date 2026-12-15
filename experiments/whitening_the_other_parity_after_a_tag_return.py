"""Split every actual orbit by one parity, including the translated blanks.

Keep the whole physical Fourier outcome in the return, and charge both
conditional entropies on the corresponding purification. The last test
only concerns whitening and does not implement a decoder.
"""
from itertools import product
from math import sqrt
import numpy as np
from transferring_the_word_reference_of_a_completed_exchange import (
    adj, close, ent, C, phases, endpoint, feedback)

H2=np.array([[1.,1.],[1.,-1.]])/sqrt(2)
H4=np.kron(H2,H2)
I=np.eye(4)
weights=np.array([.5,.25,.25])
labels=[0,2,3]


def H(P):
    return ent(np.linalg.eigvalsh(P))


def signed_orbits():
    total=0
    for side,z,h,signs in phases():
        # The helper permutation uses the local printed cubic only.
        # It requires neither h nor the other action.
        word=signs[0,:32]
        physical=signs*np.kron([1,(-1)**h],np.ones(32))
        for v in range(1,32):
            reps=np.flatnonzero(np.arange(32)<(np.arange(32)^v))
            j=np.array([[y,y^v] for y in reps])
            order=np.hstack([j+32*((word[j]<0)^t) for t in [0,1]])
            close(np.sort(order.ravel()),np.arange(64))
            # In each block, Walsh transforms at both ends leave the two
            # Fourier coordinates differing by the indicated XOR.
            perm=np.zeros((64,4,4))
            for active in [False,True]:
                k=np.arange(32)+(0 if active else 32)
                y=2*int(active)+(C[:,v]<0).astype(int)
                close(np.bincount(y,minlength=4),
                      [0,0,16,16] if active else [16,16,0,0])
                perm[k]=I[I.argmax(axis=0)[None]^y[:,None]]
            raw=physical[:,order]
            paired=np.einsum("ab,ijb,bc->ijac",H4,raw,H4)
            close(paired,raw[:,:,:1,None]*perm[:,None])
            even=np.flatnonzero(C[:,v]>0)
            # Correct translations with all active labels, not only the
            # active labels inside the same half.
            close(physical[:32,None]*np.tile(C[even],(1,2))[None],
                  physical[np.arange(32)[:,None]^even])
            total+=1
    print("signed splits",total,"four-element Fourier blocks",total*64*16)


def returned(programs,probs):
    # Arrays: exterior, physical flag, physical Fourier value, sent
    # qubit, helper flag, and helper Fourier value. The flag pair is
    # initially a shared pure state with the listed Schmidt weights.
    n=len(probs)
    v=np.zeros((3,n,4,2,n,4),dtype=complex)
    for i,j,t in product(range(3),range(n),range(4)):
        v[i,j,t,:,j,t^labels[i]]=sqrt(weights[i]*probs[j]/4)*programs[j][t]
    def reduced(w,axes):
        inds=tuple(axes)+tuple(i for i in range(w.ndim) if i not in axes)
        W=w.transpose(inds).reshape(np.prod([w.shape[a] for a in axes]),-1)
        return W@adj(W)
    def entropy(*a):
        return H(reduced(v,a))
    fee=(entropy(3,4,5)-entropy(4,5)+entropy(1,2,3)-entropy(1,2))/2
    stats=[]
    for i in range(3):
        ket=v[i]/sqrt(weights[i])
        helper=reduced(ket,(3,2,4))
        physical=reduced(ket,(0,1))
        close(physical,np.kron(np.diag(probs),I/4))
        close(reduced(ket,(3,4)),np.kron(np.diag(probs),I/4))
        stats.append(helper)
    chi=H(sum(p*rho for p,rho in zip(weights,stats)))-sum(
        p*H(rho) for p,rho in zip(weights,stats))
    close(2*fee,chi)
    return fee,stats


def partial():
    copies=np.eye(2)[np.arange(4)//2]
    full,_=returned([copies],[1.])
    close(full,.5)
    for c in [0.,.4,.8,.999]:
        p=np.array([[1.,0.],[c,sqrt(1-c*c)]])[np.arange(4)%2]
        cheap,st=returned([p],[1.])
        close(st[0],st[1])
        close(cheap,.5*H(.75*np.outer(p[0],p[0])+.25*np.outer(p[1],p[1])))
        for prob in [.125,.1875,.25]:
            mix,(idle,even,odd)=returned([copies,p],[1-prob,prob])
            close(mix,(1-prob)*full+prob*cheap)
            # The shared subspace for idle vs even is precisely the
            # parity branch; orthogonal on the full tag branch.
            def supp(R):
                t,Q=np.linalg.eigh(R)
                A=Q[:,t>1.e-10]
                return A@adj(A)
            common=supp(idle)@supp(even)
            close(common,adj(common))
            close(np.trace(common@idle),prob)
            close(np.trace(common@even),prob)
            # In the odd helper state this same physical branch is
            # selected by rejecting the support of even on the full
            # branch. There is no need to divide by c^2 near zero.
            P=supp(odd)
            Q=P@supp(even)@P
            test=np.zeros((16,16),complex)
            test[:8,:8]=P[:8,:8]
            close((Q-c*c*P)/(1-c*c),test)
            close(np.trace((P-test)@odd),prob)
            if prob==.125:
                print("overlap",c,"parity %.9f mixed %.9f ratio %.1f"%(
                      cheap,mix,(1-prob)/prob))
    theta=np.array([0.,.38,.92,1.27])
    pure=np.stack([np.cos(theta),np.exp(.61j*theta)*np.sin(theta)],axis=1)
    fee,(a,b,c)=returned([pure],[1.])
    norms=[np.linalg.norm(x@y-y@x) for x,y in [(a,b),(a,c),(b,c)]]
    assert min(norms)>.01 and fee<.4
    print("four pure programs %.9f min commutator %.9f"%(fee,min(norms)))


def whitening():
    # A direct 16-subspace saturation of the angular bound. Dimension
    # f=2 is the remaining space for r=3 and a six-dimensional message.
    # This is an abstract compression test only.
    r,f=3,2
    H=np.kron(H4,H4)
    for k in (1,2,4,5,6,8):
        L=np.eye(16)
        L[0,0]=sqrt(k)
        def overlap(Q,w):
            Y=np.linalg.qr(np.kron(Q@w,np.eye(f)))[0]
            return np.linalg.norm(Y[:f])**2
        rays=np.split(H,16,axis=1)
        close(sum(overlap(np.eye(16),v) for v in rays),f)
        total=sum(overlap(L,v) for v in rays)
        close(total,16*f*k/(k+15))
        assert (total+1.e-10>=16*r/6)==(k>=5)
        print("ratio",k,"whitened %.9f required %.9f"%(total,16*r/6))
    rng=np.random.default_rng(559)
    for j in range(64):
        k=1+j/7
        L=np.diag(np.r_[rng.uniform(1,sqrt(k),4),rng.uniform(1,sqrt(k),20)])
        U=np.linalg.qr(rng.normal(size=(24,24))+1j*rng.normal(size=(24,24)))[0]
        for T in np.split(U,4,axis=1):
            W=np.linalg.qr(L@T)[0]
            t=np.linalg.svd(T[:4],compute_uv=False)**2
            s=np.linalg.svd(W[:4],compute_uv=False)**2
            assert max(s-k*t/(1+(k-1)*t))<1.e-10
    print("ordered angle comparisons",64*4*4)


if __name__=="__main__":
    endpoint()
    signed_orbits()
    partial()
    whitening()
    feedback()
