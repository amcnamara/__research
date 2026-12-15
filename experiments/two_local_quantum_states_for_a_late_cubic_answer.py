"""Fidelity, purified phase reversal and the actual clock of a local cubic record."""
from math import ceil, cos, log2, pi, sin, sqrt
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm, svd
from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden
from reversing_the_exact_cubic_answer_with_a_noisy_pad import H, entropy


def pair(minus):
    # Positive matrices related by a diagonal congruence. Both include a
    # genuinely complex coherence in the optimal measurement basis.
    probabilities=np.array([[.25,.625,.125],[minus,.125,.875-minus]])
    cross=np.array([[1,.4j,.24],[-.4j,1,.5],[.24,.5,1]])
    assert eigvalsh(cross).min()>.1
    return np.array([np.diag(np.sqrt(p))@cross@np.diag(np.sqrt(p))
                     for p in probabilities])


def root(x):
    s,u=eigh(x)
    assert s.min()>-1.e-12
    return (u*np.sqrt(np.maximum(s,0)))@u.T.conj()


def aligned(states):
    a,b=map(root,states)
    u,s,v=svd(a@b)
    pur=np.array([a,b@v.T.conj()@u.T.conj()])
    assert norm(pur@pur.conj().transpose(0,2,1)-states)<1.e-11
    assert abs(np.vdot(*pur)-s.sum())<1.e-11
    return pur,s.sum()


def endpoints(states):
    pur,F=aligned(states)
    d=len(pur[0])
    gains=[]
    # Registers: Alice (u,pad,E), Bob v, RA (u,pad,Z), RB v.
    # Z purifies E and stays external through both passes.
    for z in hidden(3)[0][:,::2]:
        S=z.reshape(2,2).T.astype(float)
        K=S.T@S/4
        Q=np.full_like(K,.5)
        I=[]
        gap=[]
        for phase in (False,True):
            vec=np.zeros((4*d,2,4*d,2),complex)
            for i in range(4):
                u,pad=divmod(i,2)
                for v in range(2):
                    ix=slice(i*d,(i+1)*d)
                    t=S[u,v]
                    vec[ix,v,ix,v]=pur[pad^int(t<0)]*(t if phase else 1)/sqrt(8)
            state=vec.transpose(1,3,0,2).reshape(4,-1)[::3]
            p=(1+(F if phase else -F))/2
            assert norm(state@state.T.conj()-p*K-(1-p)*Q)<1.e-11
            I.append(H(vec,[2])+H(vec,[1,3])-H(vec,[2,1,3]))
            gap.append(H(vec,[1,3]))
        assert abs(I[1]-I[0]-gap[1]+gap[0])<1.e-11
        gains.append(I[1]-I[0])
    return F,np.mean(gains)


def tail(z):
    b=z**8
    p=(1-z)*(1-b)
    q=(1-z)*b
    twist=.5j*sqrt(p*q)
    A=np.array([[p,twist,0],[-twist,q,0],[0,0,z]])
    B=A[np.ix_([1,0,2],[1,0,2])].conj()
    assert eigvalsh(A).min()>0 and eigvalsh(B).min()>0 and norm(A@B-B@A)>0
    return np.array([A,B])


def posterior(states):
    diagonal=np.diagonal(states,axis1=1,axis2=2).real
    W=diagonal.sum(axis=0)/2
    q=diagonal.min(axis=0)/(2*W)
    guess=np.where(diagonal[0]>=diagonal[1],1,-1)
    # The relation by positive congruence certifies this very basis.
    M=np.diag(np.sqrt(diagonal[1]/diagonal[0]))
    assert norm(M@states[0]@M-states[1])<1.e-11
    F=np.sqrt(diagonal[0]*diagonal[1]).sum()
    K=2*ceil(.5/F)
    k=np.array([2*ceil(.5/max(F,sqrt(x))) for x in q])
    assert abs(W.sum()-1)<1.e-12 and k.max()<=K
    return F,W,q,guess,k,K


def occupancy(q,k,t):
    if t>k:
        return 0.
    th=pi/(2*k)
    return (1-q)*(t%2)*sin(th)**2+q*sin(t*th)**2


def protocol(states,z,force=None):
    F,W,q,pred,k,K=posterior(states)
    if force:
        assert force%2==0
        k[:]=force
        K=force
    pur,f=aligned(states)
    assert abs(f-F)<1.e-10
    d=len(q)
    # Alice's memory basis stores a private result. Its coherences with
    # the other labels and the full purifying register are retained.
    psi=np.zeros((4,d,2,2,8*d),complex)
    for i in range(4):
        for v in range(2):
            ind=((2*i+v)*d)
            psi[i,:,0,v,ind:ind+d]=pur[(i%2)^int(z[i//2+2*v]<0)]/sqrt(8)
    tot=np.zeros(5)
    for t in range(1,K+1):
        pulse=np.zeros((4,d,2,3,2,8*d),complex)
        for j,n in enumerate(k):
            if t>n:
                pulse[:,j,:,0]=psi[:,j]
                continue
            angle=pi/(2*n)
            c,s=cos(angle),sin(angle)
            pulse[:,j,0,0]=c*psi[:,j,0]-s*psi[:,j,1]
            for i in range(4):
                pulse[i,j,1,1+i//2]=s*psi[i,j,0]+c*psi[i,j,1]
        prob=norm(pulse[:,:,:,1:])**2
        sectors=np.array([occupancy(x,n,t) for x,n in zip(q,k)])
        assert abs(prob-W@sectors)<1.e-11
        view=pulse.reshape(8*d,3,2,-1)
        costs=[]
        for b in [2,0]:
            # The message is copied only in the active, unfinished sector.
            # Bob phases a nonblank index, returns the entire message.
            if b==0:
                for v in range(2):
                    for prefix in range(2):
                        view[:,1+prefix,v]*=z[prefix+2*v]
            h=H(view,[1])
            assert abs(h-entropy([1-prob,prob])-prob)<1.e-10
            actual=(H(view,[b,1])+H(view,[b,3])-H(view,[b])-H(view,[b,1,3]))/2
            assert -1.e-10<actual<h+1.e-10
            costs.append(actual)
        assert costs[0]+1.e-10>=prob/2
        public_length=sum(w*(entropy([p,1-p])+p) for w,p in zip(W,sectors))
        tot+=[*costs,2*h,2*public_length,prob]
        # Erase prefix. Completed labels remain blank, even if their coin is 1.
        for j,n in enumerate(k):
            if t>n:
                assert norm(psi[:,j]-pulse[:,j,:,0])==0
                continue
            psi[:,j,0]=pulse[:,j,0,0]
            for i in range(4):
                sign=-pred[j]*(-1)**(i%2)
                psi[i,j,1]=sign*pulse[i,j,1,1+i//2]
    assert abs(norm(psi)-1)<1.e-10
    for i in range(4):
        for v in range(2):
            for j,a in enumerate(pred):
                bad=1-int(a*(-1)**(i%2)!=z[i//2+2*v])
                assert norm(psi[i,j,bad,v])<1.e-11
    return tot


def average(states,force=None):
    return np.mean([protocol(states,z,force) for z in hidden(3)[0][:,::2]],axis=0)


def run():
    for states in (pair(2.**-12),pair(2.**-27),tail(1/16),tail(1/64)):
        F,W,q,pred,k,K=posterior(states)
        out,back,wire,oracle,O=average(states)
        assert wire>=oracle-1.e-11 and O<=7*F
        print("F, private, common, outgoing, back, entropy, conditional, occupancy",
              F,k,K,out,back,wire,oracle,O)
        if states[0,2,2].real in (1/16,1/64):
            z=states[0,2,2].real
            optimum=.5-.25*abs(eigvalsh(states[0]-states[1])).sum()
            assert abs(W@q-optimum)<1.e-12
            for forced in (2,2*ceil(.5/sqrt(W@q)),K):
                out,back,wire,oracle,O=average(states,forced)
                assert O+1.e-11>=.5*sqrt(z)
                print("one length",forced,"out,back,O",out,back,O)


def qubit(g,c,sign):
    s=c*sqrt(1-g*g)*sign
    return np.array([[1+g,s],[s,1-g]])/2


def same(z):
    # Each pair averages to exactly the same six-dimensional matrix.
    # Relative entropy of the two ensembles against this average is matched.
    c=1-z**4
    g=z*z

    def sh(values):
        return -sum(t*log2(t) for t in values if t>0)

    def chi(t):
        return sh([(1+t)/2,(1-t)/2])-sh(eigvalsh(qubit(t,c,1)))

    def difference(f):
        return (1-z)*(chi(g)-chi(f))-z*chi(0.)

    lo,hi=0.,1.
    assert difference(lo)<0<difference(hi)
    for _ in range(72):
        mid=(lo+hi)/2
        if difference(mid)<0:
            lo=mid
        else:
            hi=mid
    f=(lo+hi)/2
    assert abs(difference(f))<1.e-11

    def build(a,b,t):
        state=np.zeros((6,6))
        state[:4,:4]=(1-z)*np.kron(a,b)
        state[4:,4:]=z*t
        return state
    A=np.array([build(qubit(f,c,0),qubit(g,c,i),np.eye(2)/2) for i in (1,-1)])
    B=np.array([build(qubit(f,c,i),qubit(g,c,0),qubit(0.,c,i)) for i in (1,-1)])
    assert norm(A.mean(0)-B.mean(0))<1.e-12
    assert min(eigvalsh(np.concatenate((A,B))).ravel())>0
    assert all(norm(x@y-y@x)>0 for x,y in [A,B])

    def info(pair):
        return sh(eigvalsh(pair.mean(0)))-sum(sh(row) for row in eigvalsh(pair))/2

    assert abs(info(A)-info(B))<1.e-11 and abs(info(A)-(1-z)*chi(g))<1.e-11
    F,G=[endpoints(p)[0] for p in (A,B)]
    def overlap(t):
        return sqrt(1-c*c*(1-t*t))
    assert abs(F-z-(1-z)*overlap(g))<1.e-9
    assert abs(G-z*overlap(0)-(1-z)*overlap(f))<1.e-9

    # Measure aligned sign-carrying qubits. The other one is left intact.
    def inspect(pair,unitary):
        vals=np.diagonal(unitary.T@pair@unitary,axis1=1,axis2=2)
        return np.sqrt(vals[0]*vals[1]).sum()

    H2=np.array([[1,1],[1,-1]])/sqrt(2)
    T_A=np.eye(6)
    T_A[:4,:4]=np.kron(np.eye(2),H2)
    T_B=np.eye(6)
    T_B[:4,:4]=np.kron(H2,np.eye(2))
    T_B[4:,4:]=H2
    assert abs(inspect(A,T_A)-F)<1.e-9 and abs(inspect(B,T_B)-G)<1.e-9
    print("same density",z,"common information",info(A),"F and G",F,G,"ratio",G/F)


def main():
    for z in (1/16,1/64,1/256,1/1024):
        same(z)
    run()
    for small in (2.**-5,2.**-12,2.**-27):
        states=pair(small)
        F,gain=endpoints(states)
        assert norm(states[0]@states[1]-states[1]@states[0])>.1
        print("tiny input",small,"F",F,"mean flow",gain)


if __name__=="__main__":
    main()
