"""Uniform masks, concealed input dependence and receiver information."""

from math import log,log2,sqrt
import numpy as np

from a_late_cubic_parity_and_an_early_correlated_filter import signs,cubes
from checking_joint_advice_against_a_fresh_pair_of_masks import dag
from rotating_the_two_directions_of_a_quantum_receiver import H


def d(t):
    return sum(.5*x*log2(x) for x in (1+t,1-t) if x>0)


def hidden(b):
    q=1<<b
    w=np.arange(q)
    labels=cubes(b)[q//2+w//2]
    pads=(-1)**(w%2)
    answer=signs(q)[:,labels]
    assert set(np.unique(answer))=={-1,1}
    key=answer*pads[None,:]
    assert np.max(abs(key.sum(axis=0)))==0 and np.max(abs(key.sum(axis=1)))==0
    return answer,pads,key


def source(b,p,t,r):
    answer,pads,key=hidden(b)
    values=t*key
    assert r*r+t*t<=1
    rho=np.zeros((*key.shape,3,3))
    rho[:,:,0,0]=1-p
    rho[:,:,1,1]=p*(1+values)/2
    rho[:,:,2,2]=p*(1-values)/2
    rho[:,:,1,2]=rho[:,:,2,1]=p*r/2
    sig=rho.mean((0,1))
    assert np.max(abs(rho.mean(0)-sig))<1.e-12
    assert np.max(abs(rho.mean(1)-sig))<1.e-12
    assert np.max(abs(np.trace(rho,axis1=2,axis2=3)-1))<1.e-12
    sample=rho.reshape(-1,3,3)
    chi=H(sig)-np.mean([H(x) for x in sample])
    assert abs(chi-p*(d(sqrt(r*r+t*t))-d(r)))<1.e-11
    score=np.mean(answer*pads[None,:]*(rho[:,:,1,1]-rho[:,:,2,2]))
    assert abs(score-p*t)<1.e-12
    if t*r>0:
        assert np.linalg.norm(sample[0]@sample[1]-sample[1]@sample[0])>1.e-10
        assert chi>p*d(t)
    return chi,score/p


def transform(t):
    t=np.asarray(t)
    return np.divide(t,np.tanh(t),out=np.ones_like(t),where=(t!=0))


def fit(rho,V,L):
    """Integrate one send exactly by the Fourier transform on its support."""
    from rotating_the_two_directions_of_a_quantum_receiver import marginals,price
    A,AM,MB,B=marginals(V@rho@dag(V),0,(8,2,2))
    a,U=np.linalg.eigh(A)
    c,Q=np.linalg.eigh(AM)
    y,Y=np.linalg.eigh(MB)
    b,W=np.linalg.eigh(B)
    ok=c>1.e-10
    assert ok.sum()==8 and min(a)>0 and min(y)>0 and min(b)>0
    left=np.kron(np.eye(8),Y)
    mid=np.kron(np.kron(U,np.eye(2)),W)
    right=np.kron(Q[:,ok],np.eye(2))
    assert np.linalg.norm(right@dag(right)@V-V)<1.e-12
    f=(np.log(np.kron(a.repeat(2),b))[None,:,None]
       -np.log(np.tile(y,8))[:,None,None]-np.log(c[ok].repeat(2))[None,None,:])/2
    weight=(.5*(transform(L+f)+transform(L-f))-transform(f))/(transform(float(L))-1)
    matrix=np.einsum('ij,jk,ijk->ik',dag(left)@mid,dag(mid)@right,weight)
    T=left@matrix@dag(right)@V
    assert np.linalg.norm(T,2)<1+1.e-11
    return T,price((A,AM,MB,B))


def ent(vec,axes):
    order=list(axes)+[i for i in range(4) if i not in axes]
    matrix=vec.transpose(order).reshape(np.prod([vec.shape[i] for i in axes]),-1)
    s=np.linalg.svd(matrix,compute_uv=False)**2
    return -sum(t*log2(t) for t in s if t>1.e-12)


def one(a,answer,key,t,r,exact,L):
    from rotating_the_two_directions_of_a_quantum_receiver import mult
    V=np.zeros((32,16))
    rho=np.zeros((16,16))
    sig=rho.copy()
    truth=np.zeros(16)
    for w in range(8):
        pad,u,v=w%2,w//2%2,w//4
        cols=[(2*(2*u+pad)+e)*2+v for e in (0,1)]
        shift=0 if exact else t*key[a,w]
        rho[np.ix_(cols,cols)]=np.array([[1+shift,r],[r,1-shift]])/16
        sig[np.ix_(cols,cols)]=np.array([[1,r],[r,1]])/16
        for e,c in enumerate(cols):
            msg=u if exact else pad^e
            V[4*(c//2)+2*msg+v,c]=1
            truth[c]=answer[a,w]
    # Only the public mask, mode, received message and Bob's local v enter.
    O=np.diag([answer[a,4*(i%2)+2*(i//2%2)] if exact else (-1)**(i//2%2)
               for i in range(32)])
    vals,basis=np.linalg.eigh(rho)
    psi=(V@(basis*np.sqrt(vals))).reshape(8,2,2,16)
    cost=(ent(psi,[1,2])+ent(psi,[2,3])-ent(psi,[2])-ent(psi,[1,2,3]))/2
    T,C=fit(rho,V,L)
    assert abs(C-cost)<1.e-10
    alt,_=fit(sig,V,L)
    diff=np.linalg.norm(alt-T,2)
    err=np.trace((T-V)@rho@dag(T-V))
    assert err<mult(L,1/(2*L))*C+1.e-10
    target=np.diag(truth)
    assert np.linalg.norm(target@rho-rho@target)<1.e-12
    def scores(W,q):
        return [np.trace(W@q@dag(W)),np.trace(O@W@target@q@dag(W))]
    return np.array([cost,err]+scores(V,rho)+scores(T,rho)+scores(T,sig)+scores(alt,sig)),diff


def attempt(t,r,L,abort):
    """Condition on the two shared mode copies. Rejected blocks send a fixed dummy."""
    answer,pads,key=hidden(3)
    total=np.zeros(10)
    delta=0
    theta=(.6-t)/(1-t)
    p=1/64
    for a in range(8):
        for exact,rate in [(True,theta),(False,1-theta)]:
            x,diff=one(a,answer,key,t,r,exact,L)
            if rate:
                delta=max(delta,diff)
            total+=x*p*rate*(.5 if abort and a%2 else 1.)/8
    C,err,p0,s,pt,st,pi,si,pa,sa=total
    assert abs(p0-p*(.75 if abort else 1))<1.e-10 and abs(s-.6*p0)<1.e-10
    leakage=p*(1-theta)*(d(sqrt(r*r+t*t))-d(r))
    def distribution(p,s):
        return np.array([(p+s)/2,(p-s)/2,1-p])
    q=distribution(pt,st)
    g=distribution(pi,si)
    assert min(g)>0 and min(q)>0
    observed=sum(q*np.log2(q/g))
    assert observed<leakage+1.e-10
    assert np.linalg.norm(np.sqrt(q[:2])-np.sqrt(distribution(p0,s)[:2]))**2<=err+1.e-10
    if r*t>0:
        assert delta>1.e-7
    print('mask',t,r,L,abort,'joint, threshold, observed, fit gap, C, err, true, T, same, refit',
          *['%.10g'%z for z in (leakage,p0*d(.6),observed,delta,*total)])


def finite():
    """No large quantum simulation. Sum the signed rank certificate at every cut."""
    from fractions import Fraction as F
    for p in (F(1,64),F(3,256)):
        a,b=F(1,2),F(3,5)
        assert a*p*b/32>F(1,2**15)
        assert F(1,64)*(1-F(3,7))*(d(.5)-d(.4))<p*d(.6)/2
        price=5*a*a*p*b*b*2*sum(j-31 for j in range(91,2049))/(256*76)
        print('h=4097 p=',p,'price',price,float(price))
    for a in (1e-4,.1,.5,1):
        for b in (1.e-5,.1,.9,.99,1):
            t=(1-a/8)*b
            P=d(b)*log(2)
            w,z=np.log1p(t),np.log1p(-t)
            assert .5*((1+b)*w+(1-b)*z)>=(1-a/8)*P-1.e-13
            assert .5*((1+b)*w*w+(1-b)*z*z)<=2*P+1.e-13
            assert 1+a*z/8>=.5


if __name__=="__main__":
    for b in (3,5):
        for p in (1/64,.5):
            for t,r in [(.6,0.),(.3,0.),(.6,.4),(1.,0.)]:
                rate,score=source(b,p,t,r)
                print(b,p,t,r,"joint %.11g silent %.8g"%(rate,score))

    for L in (4,8):
        for t in (.1,.3,.5,.6):
            for abort in (False,True):
                attempt(t,.4,L,abort)
    finite()
