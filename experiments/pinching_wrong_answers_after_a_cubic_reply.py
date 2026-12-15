"""Perfect and imperfect replies on a single fitted output including rejection."""
from math import log,sqrt,exp,cos,sin,asin
import numpy as np
from numpy.linalg import norm,eigh
from checking_joint_advice_against_a_fresh_pair_of_masks import dag
from testing_the_entropy_price_of_a_coherent_cubic_answer import root,comm,op


def h(t):
    return -t*log(t)-(1-t)*np.log1p(-t)


def blank(p,q):
    # Correct, wrong, reject and a vacant second correct coordinate.
    true=np.diag([p*(1-q),p*q,1-p,0.])
    ref=np.diag([p/2,p/2,1-p,0.])
    F=np.diag([1.,-1.,0.,1.])
    assert abs(np.trace(F@ref))<1.e-13
    cost=p*h(q)
    for fraction in (0,1/16,1):
        a=asin(sqrt(fraction))
        U=np.eye(4)
        U[np.ix_([1,3],[1,3])]=np.array([[sin(a),-cos(a)],[cos(a),sin(a)]])
        out=U@true@dag(U)
        err=norm((U-np.eye(4))@root(true))**2
        assert abs(err-2*p*q*(1-sqrt(fraction)))<1.e-12
        assert abs(out[1,1]-fraction*p*q)<1.e-12
        if not fraction:
            assert abs(np.trace(F@out)-p)<1.e-13
            assert abs(cost/err-h(q)/(2*q))<1.e-12
            print('receiver test only',p,q,'deficit/e %.9g'%(cost/err))

def entropy(A):
    v=eigh(A)[0]
    return sum(x*log(x) for x in v if x>1.e-13)


def pinch(U,rho,tau,theta):
    # The final coordinate is wrong. The first is correct, all others reject.
    k=len(rho)-1
    C=np.diag([1.]+[0.]*(k-1))
    h=log(2-theta)
    A=h*C
    X=root(rho)[:k,:]
    Y=U[:k,:]@root(rho)
    assert norm(U[k,:]@root(rho))<2.e-7
    b=rho[k,k].real
    e=norm((U-np.eye(k+1))@root(rho))**2
    dlt=Y-X
    assert abs(e-b-norm(dlt)**2)<1.e-8
    left,s,right= np.linalg.svd(X,full_matrices=False)
    R=(left*s)@dag(left)
    L=left@right
    assert norm(R@L-X)<1.e-10
    D=entropy(rho)-np.trace(rho@op(np.log,tau)).real
    pi=tau[:k,:k]
    Dg=entropy(X@dag(X))-np.trace(X@dag(X)@op(np.log,pi)).real
    Db=b*log(b/tau[k,k].real) if b>0 else 0.
    assert Dg+Db<=D+1.e-9
    slack=Dg+np.trace(pi-X@dag(X)).real+(1-theta)*tau[0,0].real-h*rho[0,0].real
    z=norm(comm(R,A))
    assert z*z<=slack*(4*h*h+8*exp(4*h))+1.e-8
    B=dag(Y)@Y-dag(X)@X
    assert eigh(B)[0].min()>=-1.e-8
    assert np.trace((B-dag(dlt)@dlt)@dag(L)@A@L).real<=h*b+1.e-8
    gain=(np.trace(A@(Y@dag(Y)-X@dag(X)))).real
    assert gain<=h*e+2*norm(dlt)*z+1.e-8
    f=np.trace(A@Y@dag(Y)).real
    assert f<=D+(1-theta)*(tau[0,0]-tau[k,k]).real+e*(131-log(theta))+1.e-8
    return b,e,slack,z,D-Dg-Db


def stress():
    rng=np.random.default_rng(61)
    records=[]
    for k in (2,4,6):
        for rank in (1,k):
            for theta in (.01,.1,.25):
                for _ in range(8):
                    def draw(i,j):
                        return rng.normal(size=(i,j))+1j*rng.normal(size=(i,j))
                    Q=np.linalg.qr(draw(k+1,k+1))[0]
                    Y=draw(k,rank)
                    Y=np.vstack([Y/norm(Y),np.zeros((1,rank))])
                    rho=dag(Q)@Y@dag(Y)@Q
                    Z=draw(k+1,k+1)
                    tau=Z@dag(Z)/norm(Z)**2
                    records.append(pinch(Q,rho,tau,theta))
    vals=np.array(records)
    print('pinched',len(vals),'max skew %.10g min lost D %.10g'%(max(vals[:,3]),min(vals[:,4])))


def averaged(regs,L):
    """Real-axis average of a signed modular send on the given supports."""
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import transform
    def modes(x):
        s,U=eigh(x)
        return s[s>1.e-12],U[:,s>1.e-12]
    a,U=modes(regs[0])
    m,Q=modes(regs[1])
    y,Y=modes(regs[2])
    b,W=modes(regs[3])
    left=np.kron(np.eye(4),Y)
    mid=np.kron(np.kron(U,np.eye(3)),W)
    right=np.kron(Q,np.eye(2))
    freq=(np.log(np.kron(a.repeat(3),b))[None,:,None]
          -np.log(np.tile(y,4))[:,None,None]-np.log(m.repeat(2))[None,None,:])/2
    K=(.5*(transform(L+freq)+transform(L-freq))-transform(freq))/(transform(float(L))-1)
    G=left@np.einsum('ij,jk,ijk->ik',dag(left)@mid,dag(mid)@right,K)@dag(right)
    assert norm(G,2)<1+1.e-10
    return G


def active(L,q):
    """One cut, two sends, all masks on a rank two affine family with a pad."""
    from a_uniform_cubic_mask_correlated_with_two_private_inputs import hidden,ent
    from rotating_the_two_directions_of_a_quantum_receiver import marginals,price,mult
    ans=hidden(3)[0][:,::2]
    aggregate=np.zeros(8)
    for masksign in ans:
        V=np.zeros((24,4))
        P=np.eye(24)
        columns=[]
        for i in range(4):
            u=i%2
            v=i//2
            blank=12*u+v
            loaded=12*u+6+2*(1+u)+v
            columns.append((blank,loaded))
            V[blank,i]=sqrt(1-q)
            V[loaded,i]=sqrt(q)
        # Bob reads only the prefix in the message and his local bit to phase.
        for i in range(24):
            label=i//2%3
            P[i,i]=1 if not label else masksign[2*(i%2)+label-1]
        def fitted(X,receiver):
            regs=marginals(X@dag(X)/4,0,(4,3,2))
            psi=X.reshape(4,3,2,4)/2
            direct=(ent(psi,[1,receiver])+ent(psi,[receiver,3])
                    -ent(psi,[receiver])-ent(psi,[1,receiver,3]))/2
            assert abs(direct-price(regs))<1.e-11
            return averaged(regs,L),direct
        out,c=fitted(V,2)
        back,d=fitted(P@V,0)
        T=dag(back)@P@out@V
        U=P@V
        assert norm(T,2)<1+1.e-11
        err=2*(1-np.trace(dag(U)@T)/4)
        assert err<=mult(L,1/(2*L))*(c+d)+1.e-11
        for i,(j,k) in enumerate(columns):
            assert norm(np.delete(T[:,i],[j,k]))<1.e-10
            x,y=U[j,i],masksign[i]*U[k,i]
            a,b=T[j,i],masksign[i]*T[k,i]
            f=sqrt(q/(1-q))
            wrong=((a*f-b)**2)/2
            assert abs((x*f-y)**2/2)<1.e-14
            imperfect=(x*f*(1-2.**-8)-y)**2/2
            assert abs(imperfect-q*2.**-17)<1.e-12
            # The passive subspace-to-output transformation includes all rejects.
            assert abs((a*f+b)**2/2+wrong+(1-f*f)*a*a+(1-a*a-b*b)-1)<1.e-10
            aggregate+=np.array([c,d,err,(x*f+y)**2/2,imperfect,
                                 (a*f+b)**2/2,wrong,1-a*a-b*b])/32
    c,d,e,s,small,fit,bad,lost=aggregate
    assert bad<=e and bad>0 and lost>0 and abs(s-2*q)<1.e-10
    print('coherent',L,q,'out back error success perturbed-wrong fitted-correct wrong lost',
          *['%.10g'%x for x in aggregate])
    return aggregate


def comparison(p,gap,L,q):
    from math import log2
    silent=p*(1-gap)
    active_rate=gap*p/(2*q)
    assert silent+active_rate<=1
    out,back,e,success,small,correct,bad,lost=active(L,q)
    assert abs(silent+active_rate*success-p)<1.e-12
    print('rate',p,'fraction missing',gap,'active',active_rate,'charge',active_rate*(out+back))
    H=4097
    D=round(-log2(p*gap))+5
    assert 2.**-D<gap*p/8
    S=2*sum(l-1-2*D for l in range(61+2*D,(H+1)//2))
    low=gap*p*log(2)*S/(2*76*(131+log(4/gap)))
    ceiling=lambda t: (H-1)*(H*t+h(t)/log(2))/2
    upper=active_rate*ceiling(q)
    standard=p*gap*ceiling(.5)
    assert 0<low<min(upper,standard)
    print(H,'floor, exact, heralded',low,standard,upper)


if __name__=="__main__":
    for p in (1/64,1):
        for q in (1/16,2.**-12,2.**-32):
            blank(p,q)
    stress()
    for L,gap in ((4,1/4),(8,2.**-14),(16,2.**-30)):
        comparison(1/64,gap,L,1/8)
