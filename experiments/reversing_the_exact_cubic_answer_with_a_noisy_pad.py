"""True CMI on a noisy tag, and the two coherent phase entropies."""
from math import sqrt,log2
import numpy as np
from numpy.linalg import norm
from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden


def entropy(values):
    return -sum(s*log2(s) for s in values if s>1.e-13)


def H(psi,axes):
    rest=tuple(i for i in range(psi.ndim) if i not in axes)
    A=psi.transpose(tuple(axes)+rest).reshape(np.prod([psi.shape[i] for i in axes]),-1)
    if A.shape[0]>A.shape[1]:
        A=A.T
    return entropy(np.linalg.eigvalsh(A@A.T.conj()))


def sent(psi,side):
    # A, M, B, output, RA, RB
    recv=[2,3] if side=='right' else [0]
    full=recv+[4,5]
    return H(psi,recv+[1])+H(psi,full)-H(psi,recv)-H(psi,full+[1])


def launch(mask,q):
    signs=hidden(3)[0][mask,::2]
    def state(message,answer,phased):
        psi=np.zeros((8,4,2,2,8,2))
        for x in range(8):
            u,pad,tag=x//4,x//2%2,x%2
            guess=pad^tag
            for v in range(2):
                value=signs[u+2*v]
                wrong=int((-1)**guess!=value)
                amp=sqrt((q if wrong else 1-q)/8.)
                # Alice emits the unpadded guess. Bob holds the correction bit.
                psi[x,2*u+guess if message else 0,v,wrong if answer else 0,x,v]=amp*(value if phased else 1)
        assert abs(np.linalg.norm(psi)-1)<1.e-12
        return psi
    # Bob copies the correction before returning Alice's message.
    first,last=state(True,False,False),state(True,True,False)
    start,end=state(False,False,False),state(False,False,True)
    # After unloading, apply both local signs and run the two sends backwards.
    phase=np.array([[(-1)**((x//2%2)^(x%2)^o) for o in range(2)] for x in range(8)])
    assert np.allclose(state(False,True,False)*phase[:,None,None,:,None,None],
                       state(False,True,True))
    back0,back1=state(True,True,True),state(True,False,True)
    out,ret=sent(first,'right'),sent(last,'left')
    undo_ret,undo_out=sent(back0,'right'),sent(back1,'left')
    assert max(abs(out-undo_out),abs(ret-undo_ret))<1.e-10
    def held(psi):
        right=[2,3,5]
        return H(psi,[4])+H(psi,right)-H(psi,right+[4])
    hs,he=held(start),held(end)
    assert abs(hs-H(start,[2,3,5]))<1.e-11
    assert abs(he-H(end,[2,3,5]))<1.e-11
    assert he-hs<=out+ret+1.e-10
    return out,ret,undo_ret,undo_out,hs,he

def mixtures(b):
    # Sort all masks and cuts by rank and the overlap of Q with P.
    answer=hidden(b)[0][:,::2]
    h=b-1
    count=0
    gaps=[]
    examples={}
    for j in range(1,h):
        u,v=1<<j,1<<(h-j)
        A=answer.reshape((-1,v,u)).transpose(0,2,1).astype(float)
        R=0
        for S in A:
            K=S.T@S/(u*v)
            rank=int(np.linalg.matrix_rank(K))
            r=rank.bit_length()-1
            assert rank==1<<r and norm(rank*K@K-K)<1.e-10
            eta=rank*K.sum()/v
            assert -1.e-12<=eta<=1+1.e-12
            examples.setdefault((r,round(eta,14)),S)
            R+=r
            count+=1
        assert R>=len(A)*(min(j,h-j)-1)
    for (r,eta),S in examples.items():
        u,v=S.shape
        K=S.T@S/(u*v)
        Q=np.ones_like(K)/v
        for q in (2.**-30,2.**-16,1/64,.125,.5):
            c=(sqrt(1-q)+sqrt(q))/sqrt(2)
            s=(sqrt(1-q)-sqrt(q))/sqrt(2)
            V=np.concatenate((c+s*S,c-s*S))/sqrt(2*u*v)
            O=V*np.concatenate((S,S))
            assert norm(V.T@V-c*c*Q-s*s*K)<2.e-11
            assert norm(O.T@O-s*s*Q-c*c*K)<2.e-11
            gain=entropy(np.linalg.eigvalsh(O.T@O))-entropy(np.linalg.eigvalsh(V.T@V))
            diff=2*sqrt(q*(1-q))
            assert gain>=diff*(r-2)-1.e-9
            gaps.append((abs(gain/diff-r),r,eta,q))
    print('masks and cuts',b,count,'rank-overlaps',len(examples),
          'largest normalized slope correction',max(gaps))


def prices():
    for h in (257,4097):
        for q in (1/64,2.**-14,2.**-20,2.**-40):
            gap=entropy([q,1-q])
            lower=sqrt(q*(1-q))*((h*h)//4-3*(h-1))
            upper=gap*(h-1)*(h+2)/4
            weak=(2.**gap-1)*((h*h)//4)/2-2*(h-1)
            print('h',h,'q',q,'fraction',gap,'noisy',lower,'mixed',upper,'general',weak)
            assert lower>upper



def qubit_pairs():
    # Both parties hold a quantum memory. Embed the qubit by |i> -> |i>|i>.
    # Bob also has both copies of v and the two-dimensional purifying register
    # in the information test. Neither party receives any reference at runtime.
    from testing_the_entropy_price_of_a_coherent_cubic_answer import root,op
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import d
    for b in (3,5,7,9):
        r=b//2
        n=1<<r
        ans=hidden(b)[0][:,::2].reshape((-1,n,n)).transpose(0,2,1)
        for drift,tilt in ((0.,0.),(.6,.15)):
            prior=.32
            leak=.69
            nu=(1+drift*(-1.)**np.arange(n))/n
            mx=sum(nu*(-1.)**np.arange(n))
            E=np.array([[1+mx*tilt,prior],[prior,1-mx*tilt]])/2
            ref=np.zeros((2,n,2,2))
            for i in range(2):
                ref[i,:,i,:]=root(E)[i]/sqrt(n)
            # Before averaging, Bob's marginal can depend on the mask.
            # Use the fixed unconditional qubit log rather than subtracting entropies.
            expected=d(drift)+d(sqrt(prior**2+tilt**2))-d(sqrt(prior**2+mx**2*tilt**2))
            info=np.mean([d(sqrt(prior**2+(tilt+sign*leak)**2)) for sign in (-1,1)])
            expected+=info-d(sqrt(prior**2+tilt**2))
            logE=op(np.log2,E)
            costs=[]
            lines=[]
            states=np.array([[[1.+tilt*(-1.)**u+leak*sign,prior],[prior,1.-tilt*(-1.)**u-leak*sign]]
                             for u in range(2) for sign in (-1,1)])/2
            distances=np.array([-entropy(np.linalg.eigvalsh(x))-np.trace(x@logE) for x in states])
            roots=np.array([root(x) for x in states])
            for S in ans:
                which=(S==1).astype(int)+2*(np.arange(n)%2)[:,None]
                mats=roots[which]
                D=d(drift)+np.sum(nu[:,None]*distances[which])/n
                costs.append(D)
                if np.linalg.matrix_rank(S)<n:
                    continue
                V=np.zeros((n,2,n,2,2))
                for i in range(2):
                    V[:,i,:,i,:]=mats[:,:,i,:]/sqrt(n)
                U=V*S[:,None,:,None,None]
                def chi(Z):
                    M=Z.reshape(n,2,-1)
                    Mbar=(M*np.sqrt(nu[:,None,None])).reshape(2*n,-1)
                    return entropy(np.linalg.eigvalsh(Mbar@Mbar.T))-sum(nu[i]*entropy(np.linalg.eigvalsh(x@x.T))
                                                            for i,x in enumerate(M))
                f=sum(np.sqrt(nu[x]/n)*np.vdot(V[x],ref) for x in range(n))
                qi=sum(nu[x]*np.vdot(V[x],ref)**2 for x in range(n))
                P=0.
                for x in range(n):
                    row=U[x]*S[x][None,:,None,None]
                    P+=nu[x]*norm(row.sum(axis=1)/sqrt(n))**2
                first,last=chi(V),chi(U)
                assert f*f>=2**(-D)-1.e-11 and min(qi,P)>=f*f-1.e-11
                assert first<=1+(1-f*f)*r+1.e-11
                assert last>=f*f*r-1-d(drift)-1.e-11
                lines.append([D,f*f,qi,P,first,last])
            assert abs(np.mean(costs)-expected)<1.e-10
            print('qubit',b,drift,len(lines),'D all',np.mean(costs),'D full F² projection hit I0 I1',
                  np.mean(lines,axis=0))



if __name__=="__main__":
    for q in (1/16,2.**-14,.5):
        numbers=np.array([launch(a,q) for a in range(8)])
        print('crossover',q,'out, return, undo return, undo out, initial, final')
        print(numbers.mean(axis=0))
        print(numbers[np.argmax(numbers[:,5]-numbers[:,4])])
    for b in (3,5,7,9):
        mixtures(b)
    prices()
    qubit_pairs()
