"""Directed recovery and the two residual memories on the supported law."""
from unittest.mock import patch
import numpy as np
import checking_the_two_strip_identity_with_a_singular_receiver as prev
from math import log2, sqrt, cos, pi
from zero_information_on_the_two_ends_of_a_tagged_exchange import ledger
from the_two_wires_in_a_recovered_tagged_exchange import memory


def supported(rho,t,_eps):
    p,v=np.linalg.eigh(rho)
    nz=p>1.e-12
    return (v[:,nz]*np.exp(1j*t*np.log(p[nz])))@v[:,nz].conj().T


@patch.object(prev,"powered",supported)
def one(psi,gates):
    data, all_fees=prev.records(psi,gates)
    out=psi.copy()
    fees=[0.,0.]
    for i,gate in enumerate(gates):
        a,m,b=(0,1,2) if not i%2 else (2,1,0)
        H=lambda k:prev.entropy(out,k)
        fees[i%2]+=(H((a,m))+H((b,m))-H((a,))-H((b,)))/2
        out=gate@out
    assert abs(sum(fees)-all_fees)<1e-11
    for j,f in enumerate(fees):
        best=-1
        for x in np.linspace(-1.5,1.5,61):
            times=[0.,0.]
            times[j]=x+.5j
            A,B=prev.blocks(data,gates,times,None)
            if j==0:
                aa=np.vstack([np.kron(a.conj().T,np.eye(4))@out for a in A])
                bb=np.vstack([np.kron(np.eye(4),b)@psi for b in B])
            else:
                aa=np.vstack([np.kron(a,np.eye(2))@psi for a in A])
                bb=np.vstack([np.kron(np.eye(2),b.conj().T)@out for b in B])
            assert max(abs(np.linalg.norm(c)-1) for c in [aa,bb])<1e-10
            val=abs(np.vdot(aa,bb))
            if val>best:
                best=float(val)
                pos=float(x)
        print("direction, actual half cost, overlap, time, guaranteed overlap",
              j,f,best,pos,2**-f)
        assert best+1.e-10>=2**-f

def distance(W,Y,state):
    diff=W-Y
    return sqrt(max(0.,float(np.trace(state@(diff.conj().T@diff)).real)))


def two_ends():
    # One nontrivial interior bit x and the actual two 8-dimensional
    # memories. A local word factor has been removed at either endpoint.
    # The interior work includes x and a coherent pad, the ends share
    # the two masked bits from the 3033 control. Two extra output qubits
    # hold a support test and a small joint tag perturbation.
    p=8
    tag=np.repeat([1,-1],4)
    carrier=np.zeros((2,2,2,2))
    for x in range(2):
        for z in range(2):
            carrier[x,z,x^z,z]=1/sqrt(2)
    assert set(np.flatnonzero(carrier[0])).isdisjoint(np.flatnonzero(carrier[1]))
    for j in [0,1,2]:
        rest=tuple(i for i in range(3) if i!=j)
        assert np.allclose(np.stack([(c*c).sum(axis=rest) for c in carrier]),.5)
    I=np.eye(64)
    for x,b in enumerate([1,-1]):
        rho=memory(4,b)
        opposite=memory(4,-b)
        assert np.allclose((rho+opposite)/2,I/64)
        yes,no=32*rho,32*opposite
        assert np.allclose(yes@no,0)
        # x is retained as well, so norms of the two orthogonal column
        # blocks can be accumulated separately. carrier[x] has norm one.
        def embedded(theta,probe):
            a=np.stack([np.kron(t,I[[j]]) for j,t in enumerate(
                np.column_stack([np.cos(theta.ravel()),np.sin(theta.ravel())]))])
            a=a.reshape(64,-1).T
            W=np.vstack([a@yes,a@no]) if probe else np.vstack([a,np.zeros_like(a)])
            assert np.allclose(W.conj().T@W,I)
            return W
        for angle in (.14,.001,1.e-5,0.):
            l=angle*tag[:,None]+np.zeros((p,p))
            r=angle*tag[None,:]/2+np.zeros((p,p))
            V=embedded(l+r+l*r,True)
            L,R=embedded(r,False),embedded(l,False)
            dL,dR=[distance(V,Y,rho) for Y in (L,R)]
            signed=distance(L,R,rho)
            blank=distance(L,R,I/64)
            assert 3*blank**2<=4*signed**2+1.e-12
            # Average the endpoint blocks and complete the polar vector.
            projected=L.reshape(4,64,64).trace(axis1=1,axis2=2)/64
            J=np.kron((projected/np.linalg.norm(projected))[:,None],I)
            delta=distance(V,J,rho)
            assert delta<=dL+4*(dL+dR)+1.e-12
            assert distance(V,J,I/64)>=.99
            print("complement on, label, angle, individual, joint, global",
                  b,angle,dL,dR,delta,distance(V,J,I/64))

def entropy(rho):
    p=np.linalg.eigvalsh(rho)
    assert min(p)>-1.e-10 and abs(sum(p)-1.)<1.e-10
    return -sum(t*log2(t) for t in p if t>1.e-13)


def potential(a,b):
    # At a coordinate the two possible forward pure states on the
    # transcript have inner product a. The reverse overlap is b.
    # Trace out either side of the phased purification at that coordinate.
    def vectors(c):
        return np.array([[1.,0.],[c,sqrt(max(0,1-c*c))]])
    xy=np.array([[1.,1.],[1.,-1.]])
    def h(s):
        T=np.einsum("xy,xi,yj->xjyi",s,vectors(a),vectors(b)).reshape(4,4)/2
        HA=entropy(T@T.T)
        HB=entropy(T.T@T)
        assert abs(HA-HB)<1.e-11
        return HA
    return h(xy)-h(np.ones_like(xy))


def fee(c):
    return entropy(np.array([[1.,c],[c,1.]])/2)/2


def turns():
    signs,ranks=ledger(13,8275,641)
    assert ranks==[0,1,2,3,4,5,4,3,2,1,0]
    Y=[]
    for y in range(32):
        right=y<<6
        Y.append(sum(int(signs[right^(1<<i)]*signs[1<<i]*
                         signs[right]*signs[0]<0)<<(i-1) for i in range(1,6)))
    assert sorted(Y)==list(range(32))
    for w,s in enumerate(signs):
        left,right=w%64,w//64
        assert (s*signs[left]*signs[right<<6]*signs[0]
                ==(-1)**((left//2 & Y[right%32]).bit_count()))
    # Local preprocessing at the middle, including paid outer traffic
    # if implemented on the line. No charge on an outer cut is inferred.
    for angle in (0.,.03,.19,pi/2):
        alpha=np.ones((2,5))
        C=np.zeros(2)
        D=5.
        for j,t,count in [(0,.26,50),(1,angle,5),(0,pi/2,5)]:
            d0=D
            c0=C.copy()
            for m in range(count):
                i=(3*m+1)%5
                old=alpha[j,i]
                alpha[j,i]*=cos(t)
                C[j]+=fee(alpha[j,i])-fee(old)
                D=sum(potential(a,b) for a,b in alpha.T)
            change=C-c0
            assert d0-D<=2*change[j]+1.e-10
            assert abs(C[j]-sum(fee(c) for c in alpha[j]))<1.e-10
            print("reverse angle, direction, sends, phase remaining, costs",
                  angle,j,count,float(D),C.tolist())
        assert abs(D)<1.e-10 and abs(C[0]-2.5)<1.e-10
        assert abs(C[1]-5*fee(cos(angle)))<1.e-10
        assert C[1]>=0.


if __name__=="__main__":
    one(*prev.fixture())
    p=np.zeros((2,2,2,2))
    for m in range(2):
        for a in range(2):
            p[a,m,m,a]=.5
    one(p.reshape(8,2),[np.eye(8)]*3)
    two_ends()
    turns()
