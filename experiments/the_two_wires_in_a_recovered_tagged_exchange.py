"""Dimension-free price comparison and a controlled consistency check."""
import numpy as np
from math import sqrt,cos,sin,pi,log2,log1p,log
from numpy.linalg import norm


def memory(k,b):
    p=2*k
    F=np.zeros((p*p,p*p))
    for i in range(p):
        for j in range(p):
            F[i*p+j,(i//k*k+j%k)*p+j//k*k+i%k]=(-1)**(i//k+j//k)
    return (np.eye(p*p)+b*F)/(p*p)


def test(k=4):
    p=2*k
    rng=np.random.default_rng(641)
    def iso(r,shape):
        z=rng.normal(size=(np.prod(shape),r))+1j*rng.normal(size=(np.prod(shape),r))
        return np.linalg.qr(z)[0]
    def spans(t=0,sharp=False):
        if not sharp:
            a=iso(p*2,(p*3,2)).reshape(p*3,2,p,2)
            b=iso(p*2,(p*3,)).reshape(p*3,p,2)
            c=iso(p*3,(p*3,)).reshape(p*3,p,3)
            d=iso(p*3,(p*3,2)).reshape(p*3,2,p,3)
            v=np.diag([.6,.8])
            w=np.diag([1,2,3])/sqrt(14)
        else:
            c=b=np.eye(p)[:,:,None]
            a=d=np.diag(np.exp(1j*t*np.repeat([1,-1],k)))[:,None,:,None]
            v=w=np.ones((1,1))
        W=np.einsum("amix,bjy,xy->ambij",a,b,v,optimize=True).reshape(-1,p*p)
        Y=np.einsum("aix,bmjy,xy->ambij",c,d,w,optimize=True).reshape(-1,p*p)
        X=np.einsum("ajh,amix,xy->jmihy",c.conj(),a,v,optimize=True)
        Z=np.einsum("bjy,bmig,hg->jmihy",b.conj(),d,w,optimize=True)
        A=W.conj().T@Y
        assert all(norm(L.conj().T@L-np.eye(p*p))<1.e-11 for L in (W,Y))
        alpha=(A.trace()/p**2).real
        def pieces(K):
            K=K.reshape(2,k,-1,2,k,K.shape[-2],K.shape[-1])
            x,y=K[0,:,:,0],K[1,:,:,1]
            return np.einsum("imihy->mhy",x+y)/p,(x-y)/2
        x,u=pieces(X)
        y,z=pieces(Z)
        for q,r in ((x,u),(y,z)):
            assert norm(q)**2+norm(r)**2/k<=1+1.e-11
        assert abs(np.vdot(x,y)-A.trace()/p**2)<1.e-11
        rates=[]
        for s in (-1,1):
            B=(memory(k,s)@A).trace()
            assert abs(B-np.vdot(x,y)-s*np.vdot(u,z)/k**2)<1.e-11
            assert abs(B.real-alpha)<=(1-alpha)/k+1.e-11
            rates.append(float(B.real))
        if sharp:
            assert abs(rates[1]-alpha-(1-alpha)/k)<1.e-11
        return [float(alpha),*rates]
    for _ in range(4):print("mixed",spans())
    for t in (pi/2,.2,.001): print("sharp",spans(t,True))


def remainder():
    # Uhlmann geometry in a perturbation of a perfectly blank delivery.
    # Alice keeps F and sends a controlled rotation of its partner M.
    # For the trial reconstruction retain the original pair on the sender,
    # undoing its controlled rotation and preparation locally. The opposite
    # receiving half prepares an unrotated pair, keeping M. Its purifier F
    # is assigned back to the sender for the comparison.
    p=8
    I=np.eye(p)
    for theta in (.2,.01,.0001):
        # Before the transfer the sender carries a label and a superposition
        # in M. The new uncorrelated pair has amplitude diag(sqrt(.4),sqrt(.6)).
        X=np.zeros((p,2,2,p))
        for i in range(p):
            ang=theta*(-1)**(i//4)
            R=np.array([[cos(ang),-sin(ang)],[sin(ang),cos(ang)]])
            X[i,:,:,i]=np.diag(np.sqrt([.4,.6]))@R
        Y=np.einsum("ij,mf->imfj",I,np.diag(np.sqrt([.4,.6])))
        # Destination coordinates Alice label,F,M,Bob label.
        def full(A):
            return np.einsum("afmi,bj->afmbij",A,I).reshape(-1,p*p)
        V,U=full(X),full(Y)
        assert abs(norm(V-U)/p-2*sin(theta/2))<1.e-11
        # Check actual state and fully mixed overlap. In U the environment F
        # is on Alice *after* recovery. This F is entangled with M.
        for b in (-1,1):
            rho=memory(4,b)
            E=(V-U).conj().T@(V-U)
            d=(rho@E).trace()
            assert abs(d-4*sin(theta/2)**2)<1.e-12
        assert np.linalg.matrix_rank(Y[0,:,:,0])==2
        # Uhlmann alignment at fixed pure reference via trace norm.
        S=X.transpose(0,1,3,2).reshape(2*p,-1)/sqrt(p)
        T=Y.transpose(0,1,3,2).reshape(2*p,-1)/sqrt(p)
        fid=np.linalg.svd(S@T.T,compute_uv=False).sum()
        assert 1-fid<=2*sin(theta/2)**2+1.e-13
        price=[half(V,memory(4,b),2*p,p) for b in (-1,1)]
        print("actual price",price)
        print("two-way, local alignment",theta,norm(V-U)/p,sqrt(2*max(0,1-fid)))


def entropy(D):
    return -sum(x*log2(x) for x in np.linalg.eigvalsh(D) if x>1.e-13)


def half(V,rho,a,b):
    # V outputs sender remainder, message qubit, receiver.
    out=(V@rho@V.conj().T).reshape(a,2,b,a,2,b)
    AM=out.trace(axis1=2,axis2=5)
    MB=out.trace(axis1=0,axis2=3)
    A=AM.trace(axis1=1,axis2=3)
    B=MB.trace(axis1=0,axis2=2)
    c=(entropy(AM.reshape(2*a,2*a))+entropy(MB.reshape(2*b,2*b))
       -entropy(A)-entropy(B))/2
    assert c>-1.e-11
    return float(c)


def joint():
    # A small isometry on the two actual payloads. The flag in flight
    # depends on both endpoint tags. Projection to either untouched site
    # averages its tag. This tests a single wire inequality, not a protocol.
    k=4
    p=2*k
    I=np.eye(p)
    def iso(theta):
        f=np.stack([np.cos(theta),np.sin(theta)],axis=2)
        return np.einsum('ijm,ia,jb->imjab',f,I,I).reshape(2*p*p,-1)
    def charges(T):
        return np.array([half(T,memory(k,b),p,p) for b in (-1,0,1)])
    t=np.repeat([1,-1],k)
    # Symmetric and antisymmetric probes, including a nonseparable angle.
    for z in (.2,.03,.001):
        angles=z*(t[:,None]+t[None,:]/2+np.outer(t,t)/4)
        V=iso(angles)
        theta=np.angle(np.exp(1j*angles).mean())
        Q=iso(np.full((p,p),theta))
        dist=norm(V-Q)/p
        left,right=(norm(V-iso(np.broadcast_to(
                np.angle(np.exp(1j*angles).mean(axis=j,keepdims=True)),(p,p))))/p
                    for j in (0,1))
        assert dist<=2*max(left,right)+1.e-12
        C,D=charges(V),charges(Q)
        assert max(abs(D))<1.e-11
        assert 1.e-9<max(C)-min(C)<=320*max(left,right)
        print("joint",z,left,right,dist,C.tolist())


def consistency():
    # On the actual memory eigenvalue +1 relative to the requested sign,
    # activation is rare. On the complementary half it becomes certain.
    for n in (2,4,8,16,32,128,1024,65536,2**30):
        theta=pi/(2*n)
        p=sin(theta)**2
        bit=-p*log2(p)-(1-p)*log1p(-p)/log(2)
        fee=n*(bit+19*p)  # half the iterations nonblank, both directions
        if n<2000:
            R=np.array([[cos(theta),-sin(theta)],[sin(theta),cos(theta)]])
            psi=np.eye(2)[[0,0]]
            for i in range(n):
                psi=psi@R.T
                assert abs(psi[0,1]**2-(1-i%2)*p)<1.e-11
                psi[0,1]*=-1.
            assert np.allclose(psi,np.eye(2))
        print("iterations, deliveries, per-cut information upper",n,2*n,fee)
    # Actual two memory states for both sign choices, without using
    # the answer as the input of a preparation circuit.
    I=np.eye(64)
    W=64*memory(4,1)-I
    for n in (4,64):
        t=pi/(2*n)
        R=np.array([[cos(t),-sin(t)],[sin(t),cos(t)]])
        for b in (-1,1):
            gate=np.block([[I,np.zeros_like(I)],[np.zeros_like(I),-b*W]])
            out=np.linalg.matrix_power(gate@np.kron(R,I),n)[:,:64]
            for s in (-1,1):
                assert abs((out[64:]@memory(4,s)@out[64:].T).trace()-int(s!=b))<1.e-11
    print("both joint support tests on all 64 input columns pass")
    for t in (1,2,4,8,32):
        denom=(2*(320*t+100)*5**t)**2
        assert 100*(5**t-1)/(2*sqrt(denom))<.25
        print("cap, gap denominator",t,denom)


if __name__=="__main__":
    test()
    remainder()
    joint()
    consistency()
