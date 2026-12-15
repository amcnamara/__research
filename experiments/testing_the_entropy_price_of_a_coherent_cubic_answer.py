"""A relative entropy tilt before comparing two outputs of a cubic protocol."""
from math import exp,log,sqrt,cos,sin
import numpy as np
from numpy.linalg import eigh,norm
from checking_joint_advice_against_a_fresh_pair_of_masks import dag


def op(f,X):
    s,V=eigh(X)
    return (V*f(s))@dag(V)


def comm(A,B):
    return A@B-B@A


def derivative(logref,F,t):
    # H = (log tau + t F)/2. Take logarithmic means, including equal levels.
    lam,U=eigh((logref+t*F)/2)
    v=np.exp(lam)
    den=lam[:,None]-lam[None,:]
    ratio=np.divide(v[:,None]-v[None,:],den,out=np.broadcast_to(v,den.shape).copy(),
                    where=np.abs(den)>1.e-13)
    M=(U*v)@dag(U)
    deriv=U@(ratio*(dag(U)@F@U)/2)@dag(U)
    assert norm(deriv-M@F/2)<=norm(comm(M,F))/2+1.e-12
    return M,deriv


def bad_product():
    F=np.diag(np.log1p([.6,-.6,0]))
    U=np.array([[.8,.6,0.],[.6,-.8,0.],[0.,0.,1.]])
    for k in (2,16,80,400,4000):
        d=np.array([log(.9)-np.log1p(2.**-k),log(.9)-np.log1p(2.**-k)-k*log(2),log(.1)])
        A=(U*d)@dag(U)
        M0,_=derivative(A,F,0)
        for t in (0,.2,.5,.7,1):
            M,X=derivative(A,F,t)
            assert norm(comm(M,F))<=exp(1.5*norm(F,2)*t)*norm(comm(M0,F))+1.e-11
            if t==.5:
                h=.0002
                fd=(op(np.exp,(A+(t+h)*F)/2)-op(np.exp,(A+(t-h)*F)/2))/(2*h)
                assert norm(fd-X)<1.e-8<.09<norm(X-M@F/2)
                print('log gap',k,'wrong derivative %.8g'%norm(X-M@F/2),
                      'skew growth %.8g'%(norm(comm(M,F))/norm(comm(M0,F))))


def rotations():
    # Binary noncommuting input stress test. The same tilt is used on both laws.
    b=.6
    k=np.log1p([b,-b])
    V=np.eye(2)
    for theta in (.1,.01,.001,.0001):
        U=np.array([[cos(theta),-sin(theta)],[sin(theta),cos(theta)]])
        x=b*sin(2*theta)
        Y=np.array([[1,x],[x,1]])/2
        tau=dag(U)@Y@U
        rho=np.diag([(1+b)/2,(1-b)/2])
        D,P,_,ref,e,*_=compressed(k,rho,tau,U,V,-log(1-b))
        assert abs(ref)<1.e-12
        q=.5*((1+x)*np.log1p(x)+(1-x)*np.log1p(-x))
        assert abs((P-D)-q)<1.e-12
        assert .69<(P-D)/e<.73
        print('tilted',theta,'deficit/error %.8g'%((P-D)/e))

def factor(f):
    return 2*f+4*f*f+8*exp(4*f)


def root(x):
    assert min(np.linalg.eigvalsh(x))>=-1.e-10
    return op(lambda s: np.sqrt(s.clip(min=0)),x)


def compressed(k,rho,tau,U,V,f):
    # The mask, flag word and target are fixed in this direct sum block.
    # k is diagonal on actual outputs and zero on loss of fitted norm.
    R,S=root(rho),root(tau)
    logTau=op(np.log,tau)
    rel=np.trace(rho@(op(np.log,rho)-logTau))
    out=U@R@dag(U)
    ref=U@S@dag(U)
    tilt=dag(U)@(k[:,None]*U)
    ideal=dag(V)@(k[:,None]*V)
    measured=np.trace(rho@tilt)
    goal=np.trace(rho@ideal)
    base=np.dot(np.diag(U@tau@dag(U)),np.expm1(k))
    slack=rel-measured+base
    error=norm((V-U)@R)**2
    # The full matrices have kernels. The limiting exponential is on supp(ref).
    M=op(np.exp,(logTau+tilt)/2)
    Mfull=U@M@dag(U)
    skew=lambda X: norm((k[None,:]-k[:,None])*X)
    skew0=norm((np.exp(k[None,:]/2)-np.exp(k[:,None]/2))*ref)
    x,y,z=norm(R-M),skew0/sqrt(2),skew(out)
    remainder=1+base-norm(M)**2
    assert y*y<=remainder+2.e-11
    assert x*x<=slack-remainder+2.e-11
    assert skew(Mfull)<=exp(1.5*f)*skew(ref)+2.e-11
    assert z<=2*f*x+sqrt(8)*exp(2*f)*y+2.e-11
    assert goal-measured<=2*sqrt(error)*z+2*f*error+2.e-11
    assert goal-rel-base<=factor(f)*error+2.e-11
    return np.array([rel,goal,measured,base,error,slack,x*x,y*y,z,skew(Mfull)])


def block(t,r,L,exact,a,beta):
    from rotating_the_two_directions_of_a_quantum_receiver import mult
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden,fit
    answer,_,key=hidden(3)
    V=np.zeros((32,16))
    rho=np.zeros((16,16))
    tau=np.zeros_like(rho)
    groups=[]
    for w in range(8):
        pad,u,v=w%2,w//2%2,w//4
        i=4*(2*u+pad)+v
        cols=[i,i+2]
        groups.append(cols)
        shift=0 if exact else t*key[a,w]
        rho[np.ix_(cols,cols)]=np.array([[1+shift,r],[r,1-shift]])/16
        tau[np.ix_(cols,cols)]=np.array([[1,r],[r,1]])/16
        for e,col in enumerate(cols):
            message=u if exact else pad^e
            V[4*(col//2)+2*message+v,col]=1
    assert np.array_equal(V.T@V,np.eye(16))
    T,cost=fit(rho,V,L)
    u=np.vstack([T,root(np.eye(16)-dag(T)@T)])
    v=np.vstack([V,np.zeros((16,16))])
    assert norm(dag(u)@u-np.eye(16))<1.e-11
    err=norm((u-v)@root(rho))**2
    assert abs(err-2*(1-np.trace(dag(V)@T@rho)))<1.e-11
    assert err<mult(L,1/(2*L))*cost+1.e-11
    response=[answer[a,4*(i%2)+2*(i//2%2)] if exact else (-1)**(i//2%2)
              for i in range(32)]
    vals=[]
    for w,cols in enumerate(groups):
        target=answer[a,w]
        sign=np.array(response+[0]*16)*target
        k=np.log1p(beta*sign)
        vals.append(compressed(k,rho[np.ix_(cols,cols)]*8,tau[np.ix_(cols,cols)]*8,
                               u[:,cols],v[:,cols],-log(1-beta)))
    stats=np.mean(vals,axis=0)
    assert abs(stats[4]-err)<1.e-10
    return np.r_[stats,cost,norm((V-T)@root(rho))**2]


def masks(t,r,L,beta):
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import d
    theta=(beta-t)/(1-t)
    paid,kept=np.zeros(12),np.zeros(12)
    for exact,portion in ((False,1-theta),(True,theta)):
        for a in range(8):
            data=block(t,r,L,exact,a,beta)*portion/512
            paid+=data
            kept+=data*(.5 if a%2 else 1)
    # The extra mask-dependent rejection preserves the joint information term.
    assert abs(paid[0]-(1-theta)*(d(sqrt(r*r+t*t))-d(r))*log(2)/64)<1.e-10
    assert abs(kept[1]-3*d(beta)*log(2)/256)<1.e-10
    assert kept[1]<=paid[0]+kept[3]+factor(-log(1-beta))*kept[4]+1.e-10
    assert kept[4]>kept[-1] and kept[8]>0
    print('signed',t,r,L,beta,'all D, kept goal, fitted, ref, error, slack on active,',
          'root², half², skew, tilted skew, C, raw error',
          *['%.9g'%v for v in np.r_[paid[0],kept[1:]]])


def weak(h,p,beta,delta):
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import d
    from math import log2
    r=.5*sqrt(delta)
    quantum=d(sqrt(r*r+beta*beta))-d(r)
    theta=1-(1-delta)*d(beta)/quantum
    assert delta<=theta<1.4*delta
    f=-log(1-beta)
    D=round(-log2(p*beta*delta))+5
    assert 2**(-D)<=delta*p*beta/4
    S=2*sum(l-1-2*D for l in range(61+2*D,(h+1)//2))
    assert h%2==1 and S>0
    floor=delta*p*beta*beta*S/(4*76*factor(f))
    # Coherent return on h variable flags, the pad can be ignored.
    z=beta*beta/(2*(1+sqrt(1-beta*beta)))
    H= -z*log2(z)-(1-z)*log2(1-z)
    cap=p*(h-1)*(h*z+H)/2
    assert 0<floor<delta*cap
    print('rank',h,'beta',beta,'deficit',delta,'quantum mode',theta,
          'floor, mixed upper, qubit upper',*['%.9g'%v for v in [floor,delta*cap,theta*cap]])

if __name__=="__main__":
    bad_product()
    rotations()
    for L in (4,8):
        for beta,t,r in ((.6,.3,.4),(.9,.75,.6),(.25,.15,.1),(.0625,.059,.05)):
            masks(t,r,L,beta)
    for beta in (.6,1/16,1/256):
        for delta in (1/8,1/1024,2.**-18):
            weak(4097,3/256,beta,delta)
