"""Compare coherent movement of one register across two correlated local memories."""
import math
import numpy as np

from zero_information_on_the_two_ends_of_a_tagged_exchange import cubic


def marginal(rho,d):
    k=len(rho)//d
    blocks=rho.reshape(d,k,d,k)
    return blocks.trace(axis1=1,axis2=3),blocks.trace(axis1=0,axis2=2)


def power(X,a):
    p,V=np.linalg.eigh(X)
    assert p.min()>-1.e-12
    keep=p>1.e-12  # inverse powers act on the support
    return (V[:,keep]*p[keep]**a)@V[:,keep].conj().T


def coefficients(rho,d):
    a,b=marginal(rho,d)
    tilde=np.kron(np.eye(d),power(b,-.5))@rho@np.kron(power(a,-.5),np.eye(len(b)))
    table=tilde.reshape((d,len(b),d,len(b))).transpose((0,2,1,3)).reshape(d*d,-1)
    SV=np.linalg.svd(table,compute_uv=False)
    assert abs(SV[0]-1)<1.e-11
    return SV


def triangle(weights,phases):
    out=np.zeros((9,9),complex)
    for (a,b),w,t in zip([(0,1),(0,2),(1,2)],weights,phases):
        e=np.eye(9)
        v=e[3*a+b]+t*e[3*b+a]
        out+=w*np.outer(v,v.conj())/np.vdot(v,v)
    return out/sum(weights)


def price(rho,P,Q,t):
    d=len(P)
    h=len(Q)
    A=power(np.eye(d)-t*t*(P.conj().T@P),.5)
    B=power(np.eye(h)-t*t*(Q.conj().T@Q),.5)
    W=np.vstack([np.kron(A,np.eye(h)),np.kron(t*P,np.eye(h))])
    Y=np.vstack([np.kron(np.eye(d),B),np.kron(np.eye(d),t*Q)])
    assert all(np.allclose(V.conj().T@V,np.eye(d*h)) for V in (W,Y))
    diff=(W-Y).conj().T@(W-Y)
    x=float(np.trace(diff@rho).real)
    y=float(np.trace(diff@np.kron(*marginal(rho,d))).real)
    return x,y


def sharp():
    P=np.diag([1,-1,0])*math.sqrt(16/15)
    for phases in ([1,1,1],[-1,-1,-1],[1j,-1,np.exp(.37j)]):
        rho=triangle([14,1,1],phases)
        sv=coefficients(rho,3)
        assert abs(sv[1]-14/15)<1.e-12
        print("triangle",phases,sv)
        for t in (.2,.03,.001):
            x,y=price(rho,P,-P,t)
            print("amplitude and cost ratio",t,y/x)
            assert y<=15*x+1.e-11
        assert y/x>14.999
    # A complex-linear predictor in the normalized Example 7 mixture.
    u,v=np.array([1.,0.]),np.array([1.,1.])/math.sqrt(2)
    S=sum(np.outer(np.kron(k,k),np.kron(k,k)) for k in (u,v))/2
    P=np.array([[1.,-2.],[0.,-1.]])
    assert abs(coefficients(S,2)[1]-1)<1.e-12
    for t in (.1,.01,.001):
        x,y=price(S,P,P,t)
        print("non-Hermitian",t,x,y,y/x)
        assert abs(x/t**4-2)<20*t*t and abs(y/t**2-2)<20*t*t


def cross_resource(rho,d,shared,rng):
    h=len(rho)//d
    v,w=shared
    r,s=v.shape
    t,u=w.shape
    a,b=d*max(r,t),h*max(s,u)
    def iso(m,n):
        X=rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
        return np.linalg.qr(X)[0]
    A=iso(2*a,d*r).reshape(a,2,d,r)
    B=iso(b,h*s).reshape(b,h,s)
    C=iso(a,d*t).reshape(a,d,t)
    D=iso(2*b,h*u).reshape(b,2,h,u)
    def contract(spec,*args):
        return np.einsum(spec,*args,optimize=True)
    W=contract("amix,bjy,xy->ambij",A,B,v).reshape(-1,d*h)
    Y=contract("aix,bmjy,xy->ambij",C,D,w).reshape(-1,d*h)
    P=contract("ajf,amix,xy->mfyji",C.conj(),A,v).reshape(-1,d,d)
    Q=contract("bjy,bmig,fg->mfyji",B.conj(),D,w).reshape(-1,h,h)
    assert np.linalg.norm(sum(np.kron(p.conj().T,q) for p,q in zip(P,Q))-W.conj().T@Y)<1.e-11
    left,right=marginal(rho,d)
    tau=np.kron(left,right)
    mu=coefficients(rho,d)[1]
    cov=0j
    for ops in (P,Q):
        eye=np.eye(ops.shape[1])
        assert np.linalg.eigvalsh(eye-sum(M.conj().T@M for M in ops))[0]>=-1.e-12
    def variance(a,p):
        return np.trace(a@p.conj().T@p).real-abs(np.trace(a@p))**2
    for p,q in zip(P,Q):
        z=np.trace((rho-tau)@np.kron(p.conj().T,q))
        assert abs(z)<=mu*math.sqrt(max(0,variance(left,p)*variance(right,q)))+1.e-11
        cov+=z
    actual=np.trace((rho-tau)@W.conj().T@Y)
    assert abs(cov-actual)<1.e-11
    X=(W-Y).conj().T@(W-Y)
    assert (1-mu)*np.trace(tau@X).real<=np.trace(rho@X).real+1.e-11
    return abs(cov)


def cross():
    rng=np.random.default_rng(72)
    tests=[]
    for i in range(3):
        def sample(h,d):
            z=rng.normal(size=(h,d))+1j*rng.normal(size=(h,d))
            return z/np.linalg.norm(z)
        # No common Schmidt basis or prior dimension is assumed.
        priors=sample(2,3),sample(4,2)
        for twist in (1,-1,1j):
            rho=triangle([14,1,1],[twist]*3)
            tests.append(cross_resource(rho,3,priors,rng))
        for d,k in [(2,3),(3,4),(2,5)]:
            for rank in (2,d*k):
                z=sample(d*k,rank)
                tests.append(cross_resource(z@z.conj().T,d,priors,rng))
    print("cross-resource probes and covariance range",len(tests),min(tests),max(tests))
    assert min(tests)>1.e-9


def schedule():
    from six_sites_and_an_unmarked_triangle_of_exchange_rays import triangle as prior
    laws,_,middle=prior()
    signs=cubic(7,137,72)
    ranks=[int(math.log2(np.linalg.matrix_rank(np.array(signs).reshape(-1,1<<j))))
           for j in range(1,6)]
    print("modulus, mask, words, ranks",137,72,len(signs),ranks)
    assert ranks==[0,1,2,1,0]
    assert sum(min(float(middle),r/2) for r in ranks)<1.84
    for w,s in enumerate(signs):
        for pad in (-1,1):
            rho=laws[s*pad]/32
            assert np.allclose(rho,triangle([14,1,1],[s*pad]*3))
            assert abs(coefficients(rho,3)[1]-14/15)<1.e-12
    # Both the input and the replacement use weighted marginals.
    rho=laws[1]/32
    left,right=marginal(rho,3)
    lam=np.diag(left)
    tau=np.kron(left,right)
    assert np.linalg.norm(tau-np.eye(9)/9)>.1
    # Project a one-sided perturbation onto both identities.
    for t in (.5,.03,.0001):
        vs=np.exp(1j*t*np.arange(3))
        center=lam@vs
        unit=center/abs(center)
        err=abs(lam@np.abs(vs-unit)**2)
        opt=abs(lam@np.abs(vs-center)**2)
        assert err<=2*opt+1.e-12
        bad=abs(lam@np.abs(vs-vs.mean())**2)
        assert bad>opt
        print("joint weighted projection, unitary, flat average",opt,err,bad)
    print("middle route",middle,"separate upper",1+middle,"price slack",1-middle)
    print("middle runs and gap denominator",[(d,(57500*d)**2) for d in (1,3,32)])


if __name__=="__main__":
    sharp()
    cross()
    schedule()
