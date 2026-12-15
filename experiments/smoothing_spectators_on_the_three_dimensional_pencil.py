"""Two independent Schmidt lists, moving qubit, and a smoothed label test.

The two controls with many copies use the exact symmetries of the
specified isometries. No input or work register is measured or postselected.
"""
from itertools import product
from math import sqrt
import numpy as np
from one_sided_lowerings_on_a_noncommuting_entangled_input import (
    norm2, power, adj, check, stack, gram)
from where_two_local_squares_stop_on_entangled_pencils import exact


I = np.eye(3)
H = np.diag([-1., .5, .5])
tol = 3.e-9


def placements(P,eta,om,tilt=False):
    # Genuine qubit placements with perturbed Schmidt lists of ranks 2,3.
    W=P.reshape(2,9).T@np.array([[1.,.17j],[.3,1.]])
    W/=sqrt(norm2(W))
    W=W.reshape(3,3,2)
    a=np.einsum("iju,kju->ik",W,W.conj())
    check(a,np.einsum("iju,iku->jk",W,W.conj()))
    q=np.eye(3)
    D=np.outer(q[0],q[2])
    f=.22*np.kron(D,q)+.18j*np.kron(q,D)+.13*np.kron(D,D)
    def iso(r,s,seed):
        E=np.outer(q[0],q[0])
        if seed==61:
            E=q-E+np.outer(q[0],q[1])
        G=.26*np.kron(E,q)+.09j*np.kron(q,D) if tilt else f
        base=np.stack((power(np.eye(9)-adj(G)@G),G),axis=1)
        L=np.einsum("xhy,si->xhsyi",base,np.eye(s,r)).reshape(18*s,-1)
        if r>s:
            keep=np.arange(9*r)%r<s
            L[:,~keep]=np.linalg.qr(L[:,keep],mode="complete")[0][:,9*s:9*r]
        rng=np.random.default_rng(seed)
        G=rng.normal(size=(9*r,9*r))+1j*rng.normal(size=(9*r,9*r))
        t,Q=np.linalg.eigh(G+adj(G))
        L=L@((Q*np.exp(.0001j*t))@adj(Q))
        check(adj(L)@L,np.eye(9*r))
        return L.reshape(9,2,s,9,r)
    A=iso(len(eta),len(om),31)
    B=iso(len(om),len(eta),61)

    R=np.kron(W,W)
    E=0.
    D=0.
    b=np.kron(a,a)
    for h,r,s0 in product(range(2),range(len(eta)),range(len(om))):
        X=A[:,h,s0,:,r]*sqrt(eta[r])
        Y=B[:,h,r,:,s0]*sqrt(om[s0])
        E+=norm2(np.einsum("ji,iku->jku",X,R)-np.einsum("ji,kiu->kju",Y,R))
        D+=np.trace(b@adj(X)@X).real+np.trace(b@adj(Y)@Y).real
        D-=2*(np.trace(b@X).conj()*np.trace(b@Y)).real
    assert 0<E<D
    print("qubit errors squared %.10f %.10f"%(E,D))
    return A,B,W,a,E,D


def complete(first,a):
    v=first@power(a)
    ext=np.linalg.qr(v.reshape(4,-1).T,mode="complete")[0][:,4:]
    full=np.concatenate((v,ext.T.reshape(-1,3,3)))
    check(gram(full,full),np.eye(9))
    return full@power(a,-.5)


def bases(W,a):
    p=np.outer(I[0],I[0])
    z=np.outer(I[0],I[1])
    X=np.array([I,p,z,np.outer(I[0],I[2])])
    Y=X.copy()
    Y[1]=I-p+z
    F=np.linalg.inv(np.linalg.cholesky(gram(X@power(a),X@power(a)))).conj()
    X,Y=(complete((F@v.reshape(4,-1)).reshape(-1,3,3),a) for v in (X,Y))
    check(X[0],I)
    w=W.reshape(9,-1)
    rho=(w@adj(w)).reshape(3,3,3,3)
    K=np.einsum("ikjl,pij,qlk->pq",rho,X.conj(),Y,optimize=True)
    check(K[:4],np.eye(9)[:4])
    check(K[:,:4],np.eye(9)[:,:4])
    lam=np.linalg.norm(K[4:,4:],2)
    G,L=(gram(T,power(a)@T@power(a)) for T in (X,Y))
    nu=np.linalg.norm((power(G,-.5)@K@power(L,-.5))[1:,1:],2)
    assert max(lam,nu)<1-1.e-5

    def form(B):
        return np.einsum("gxy,hxz,zy->gh",B.conj(),B,H)
    HA,HB=map(form,(X[:4],Y[:4]))
    assert min(np.linalg.eigvalsh(HA))<-.2
    assert min(np.linalg.eigvalsh(HB))<-.2
    check(HA[0]+HB[0],np.zeros(4))
    gap=np.linalg.eigvalsh(HA+HB)[1]
    assert gap>.001 and np.linalg.norm(HA[0])>.1
    print("joint gap %.7f residual %.7f geometric %.7f"%(gap,lam,nu))
    return X,Y,K,HA,HB,gap,lam,nu


def expand(T,M,a):
    return np.einsum("pxy,qzt,xzhsytr->pqhsr",(M@a).conj(),(M@a).conj(),
                     T.reshape(3,3,2,T.shape[2],3,3,-1),optimize=True)


def true_fee(A,B,x,y,a,base,E,D,tilt=False):
    X,Y,K,H1,H2,gap,lam,nu=base
    f=expand(A,X,a)*np.sqrt(x)
    g=(expand(B,Y,a)*np.sqrt(y)).transpose(0,1,2,4,3)
    check(norm2(f),1.)
    check(norm2(g),1.)
    k=np.einsum("ia,jb,abhsr->ijhsr",K,K,g,optimize=True)
    check(2-2*np.vdot(f,k).real,E)
    check(2-2*np.vdot(f[0,0],g[0,0]).real,D)
    h=(f[:4,:4]+g[:4,:4])/2
    miss=norm2(f)+norm2(g)-2*norm2(h)
    assert miss <= E/(1-lam)+tol
    # Same witnesses and same marked site, original paired coefficients.
    for j in range(2):
        M=h.swapaxes(j,0).reshape(4,-1)
        lhs,rhs=[np.vdot(M,H0@M).real for H0 in (H1,H2)]
        assert lhs+rhs>=gap*norm2(M[1:])-tol
        def test(z,M):
            z=z.swapaxes(j,0)
            z=z.reshape(9,-1)
            H0=np.einsum("gxy,hxz,zy->gh",M.conj(),M,H)
            check(np.vdot(z,H0@z),0.)
        test(f,X)
        test(g,Y)
        if tilt and j==0:
            w=h[:,:,1].reshape(4,-1)
            v1,v2=[np.vdot(w,H0@w).real for H0 in (H1,H2)]
            assert v1<0<v1+v2
            print('tilted mark h=1: %.9f %.9f sum %.9f'%(v1,v2,v1+v2))
        print("site",j,"separate %.9f %.9f sum %.9f"%(lhs,rhs,lhs+rhs))

    # Truncate each input list using the other list as the retained output.
    def transfer(f,g,x,y):
        kappa=np.linalg.cond(a)
        for r in range(1,len(x)+1):
            for t in [sqrt(E/r),.0005,.0015,.01,.7]:
                tail=norm2(g[:,:,:,y<t,:])
                err=norm2(g[:,:,:,:,r:])
                assert norm2(f[:,:,:,:,r:])<=x[r:].sum()+tol
                assert err<=2*x[r:].sum()+4*miss+tol
                unweighted=norm2((g[:,:,:,:,:r]/np.sqrt(y)[:,None])[:,:,:,y<t,:])
                assert unweighted<=kappa**2 * 2*r+tol
                assert tail<=err+t*unweighted+tol
        best=sum(np.minimum(x,E))
        check(best,min(E*r+x[r:].sum() for r in range(len(x)+1)))
        return best
    print("head costs %.10g %.10g"%(transfer(f,g,x,y),transfer(g.transpose(0,1,2,4,3),
                                        f.transpose(0,1,2,4,3),y,x)))


def label(M,a,i):
    # M[1] completes the local diagonals. Its mate need not be diagonal.
    V=(M[:4]@power(a)).reshape(4,9).T
    system=np.concatenate((M[:4].conj(),M[:4].transpose(0,2,1))).reshape(8,9)
    target=np.r_[np.zeros(4),np.eye(4)[i]]
    F=np.linalg.lstsq(system,target,rcond=None)[0]
    check(system@F,target)
    z=power(a,-.5)
    L=(z@F.reshape(3,3)@z).T
    N=adj(V)@np.kron(I,L)@V
    check(N[:,0],0.)
    check(N[0],np.eye(4)[i])
    c=1+np.linalg.norm(L,2)**2
    Q=power(c*I-adj(L)@L)
    outside=adj(V)@np.kron(I,adj(L)@L+adj(Q)@Q)@V-adj(N)@N
    check(outside,c*np.eye(4)-adj(N)@N)
    return L,Q,c,N


def smooth(A,g,d,l,r,t):
    if d==1:
        return A
    Y=A.reshape(2,d,l,d,r)
    u=np.einsum("hxsyz,xy->hsz",Y,g.T)
    return t*A+(1-t)*np.einsum("xy,hsz->hxsyz",I,u).reshape(A.shape)


def spectator_test(T,M,a,J,eta,om,t):
    n=len(J)
    d=3**n
    if n==1:
        j=J[0]
        p=T.reshape(3,3,2,len(om),3,3,len(eta))
        V=p.transpose(j,2,1-j,3,4+j,5-j,6).reshape(d,6*len(om),d,-1)
        g=a
    else:
        V=T.reshape(d,2*len(om),d,-1)
        g=np.ones((1,1))
    x=np.kron(g,np.diag(eta))
    y=np.kron(np.eye(2),np.kron(g,np.diag(om)))
    D=len(g)
    matched=np.array([stack(z) for z in product(M[:4],repeat=n)])
    root=stack([power(a)]*n)
    vec=matched@root
    coef=np.einsum("pxy,xoyi->poi",(vec@root).conj(),V,optimize=True)
    xhalf=power(x)
    real=np.einsum("xoyi,yz,ik->xozk",V,root,xhalf,optimize=True)
    C=coef@xhalf
    fit=np.einsum("pxy,poi->xoyi",vec,C,optimize=True)
    nums=np.array(list(product(range(4),repeat=n)))
    result=[]
    for i in [2,3]:
        L,Q,c,N=label(M,a,i)
        idx=[i*4**(n-1-j) for j in range(n)]
        A=coef[idx]
        Sm=np.array([smooth(v,g,D,len(om),len(eta),t) for v in A])
        Ev=np.array([smooth(v,g,D,len(om),len(eta),0.) for v in A])
        B=Sm.conj()
        K=sum(adj(b)@b for b in B)
        assert np.linalg.norm(K,2)<1+tol
        def terms(F):
            return [np.kron(stack(F if j==u else I for u in range(n)),B[j])
                    for j in range(n)]
        Z=[sum(terms(L))]+terms(Q)
        def response(A):
            return sum(norm2(A.reshape(-1,d*len(x))@R.T) for R in Z)
        xi=response(real)
        th=response(fit)
        check(xi,c*np.trace(x.T@K).real)
        vacuum=sum(C[z]@b.T for z,b in zip(idx,B))
        def geo(v):
            return sum(norm2(power(y,.25)@v0@power(x,.25)) for v0 in v)
        G=geo(Ev)+t*geo(A-Ev)
        check(np.trace(power(y)@vacuum),G)
        base=c*norm2(fit.reshape(-1,len(x))@power(K).T)
        loss=0.
        crude=0.
        for j in range(n):
            w=C@B[j].T
            Vj=stack(N if u==j else np.eye(4) for u in range(n))
            loss+=norm2(Vj@w.reshape(4**n,-1))
            crude+=norm2(w[nums[:,j]>0])
            # Check heavy input columns vs the actual blockwise Cauchy terms.
            for v in coef[nums[:,j]>0]:
                square=0.
                for r0 in range(len(eta)):
                    X=v[:,r0::len(eta)]
                    R=Sm[j][:,r0::len(eta)]
                    F,L2=adj(X)@X,adj(R)@R
                    u1,u2=sqrt(np.trace(g@F@F).real),sqrt(np.trace(g@L2@L2).real)
                    val=norm2(X@power(g)@adj(R))
                    assert val<=u1*u2+tol
                    assert u2<=norm2(A[j][:,r0::len(eta)]@power(g))+tol
                    square+=sqrt(eta[r0]*u1*u2)
                assert norm2(v@xhalf@B[j].T)<=square**2+tol
        assert loss<=np.linalg.norm(N,2)**2*crude+tol
        assert th>=base+norm2(vacuum)-loss-tol
        assert 2*norm2(vacuum)>=G**2-tol
        result.append([G,loss,crude,norm2(vacuum),th-base])
    return result

def small(P):
    for eta,om in [(np.ones(1),np.ones(1)),
                   (np.array([.998,.002]),np.array([.998,.001,.001])),
                   (np.array([1.-2.**-34,2.**-34]),np.array([.97,.02,.01]))]:
        A,B,W,a,E,D=placements(P,eta,om)
        base=bases(W,a)
        true_fee(A,B,eta,om,a,base,E,D)
        X,Y=base[:2]
        t=np.linalg.eigvalsh(a)[0]/40
        records=[]
        for J in [[0],[1],[0,1]]:
            records+=spectator_test(A,X,a,J,eta,om,t)
            records+=spectator_test(B,X,a,J,om,eta,t)
        print(len(records),"smoothed labels G/loss/nonvac/vacuum/gain maxima",
               "%.8g %.8g %.8g %.8g %.8g"%tuple(np.max(records,axis=0)))
    A,B,W,a,E,D=placements(P,np.array([.998,.002]),np.array([.998,.001,.001]),True)
    true_fee(A,B,np.array([.998,.002]),np.array([.998,.001,.001]),a,base,E,D,True)
    return W,a



def selected(P):
    # Both resources are ∑ |rr>/√n. In the r-th Schmidt sector update only r.
    W=P.reshape(2,9).T/sqrt(5)
    W=W.reshape(3,3,2)
    a=np.einsum("iju,kju->ik",W,W.conj())
    check(a,np.array([[3,1,0],[1,1,0],[0,0,1]])/5)
    p,z=np.outer(I[0],I[0]),np.outer(I[0],I[2])
    X=np.array([I,p,np.outer(I[0],I[1]),z])
    M=np.linalg.inv(np.linalg.cholesky(gram(X@power(a),X@power(a)))).conj()
    X=(M@X.reshape(4,-1)).reshape(4,3,3)
    check(X[3],sqrt(5)*z)
    _,_,_,N=label(X,a,3)
    check(norm2(N[:,3]),2.5)
    check(N[:,:3],0.)
    for t in [.5,2.**-12]:
        c=1-sqrt(1-t)
        A=np.stack([I-c*(adj(z)@z),sqrt(t)*z],axis=1)
        check(adj(A.reshape(6,3))@A.reshape(6,3),I)
        eps=norm2(np.einsum("jhi,iku->jhku",A,W)-np.einsum("jhi,kiu->khju",A,W))
        check(eps,2*c*c/5)
        C=np.einsum("pxy,xhy->ph",(X@a).conj(),A)
        pop=t/5
        check(norm2(C[3]),pop)
        check(norm2(C[0]),(1-c/5)**2)
        for n in (1,2,8,64,2**20):
            # For n<=64 contract the resource and wire indices as well.
            # Each singleton acts on its own diagonal block and has no
            # coefficient on the other blocks. Cross terms vanish exactly.
            if n<=64:
                vac=np.zeros((2*n,2*n),complex)
                loss=0.
                for j in range(n):
                    Pj=np.outer(np.eye(n)[j],np.eye(n)[j])
                    Aj=np.kron(C[3,:,None],Pj)
                    vac+=Aj@adj(Aj)/sqrt(n)
                    loss+=norm2(N[:,3])*norm2(Aj@adj(Aj))/n
                check(norm2(vac),pop**2)
                check(loss,2.5*pop**2)
                check(np.trace(vac)/sqrt(n),pop)
            influence=(1-(1-c/5)**2)/n
            check(influence*n,pop+4*c*c/25)
            assert influence**2*n<=1.31*pop**2/n
        print("selector t %.7g e² %.8g d %.8g, n 2^20, influence %.8g ratio %.6g"%
              (t,eps,2*influence*n,influence,2.5))


def growing(W,a):
    # Wire dimension n+1. Both placements use the exact same lowering.
    z=np.outer(I[0],I[2])
    F=adj(z)@z
    check(F@F,F)
    p=np.trace(a@F).real
    mean=np.trace(a@z)
    rho=W.reshape(9,-1)@adj(W.reshape(9,-1))
    check((np.kron(z,I)-np.kron(I,z))@rho,0.)
    joint=np.array([[np.trace(rho@np.kron(x,y)).real for y in (I-F,F)]
                    for x in (I-F,F)])
    check(joint.sum(0),[1-p,p])
    check(joint.sum(1),[1-p,p])
    check(joint[1,1],0.)
    answer=p-abs(mean)**2
    assert answer>.12
    q=np.ones((1,1))
    for n in range(1,129):
        a0=np.zeros((n+1,n+1))
        for x,y in product((0,1),repeat=2):
            a0[x:x+n,y:y+n]+=joint[x,y]*q
        q=a0
        if n in [1,2,16,128]:
            check(q.sum(),1.)
            v=np.sqrt(1-.5*np.arange(n+1)/n)
            delta=(v[:,None]-v)**2
            E=(delta*q).sum()
            D=(delta*np.outer(q.sum(1),q.sum(0))).sum()+answer
            assert E<=.125/n+tol
            print("growing wire",n+1,"e² %.8g d %.8g lower %.8g"%(E,D,answer))


def moments(a):
    # Product-state fourth moments without a trace assumption. Dense checks
    # use a nonnormal operator on up to four qutrits.
    rng=np.random.default_rng(33)
    t=np.linalg.eigvalsh(a)[0]/40
    worst=0.
    for n in range(1,5):
        g=stack([a]*n)
        for _ in range(6):
            letters=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3))
            letters-=np.trace(a@letters,axis1=1,axis2=2)[:,None,None]*I
            check(np.trace(a@letters,axis1=1,axis2=2),0.)
            assert norm2(a@letters-letters@a)>.01
            c=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
            def make(x):
                return sum(v*x**sum(b)*stack(
                    M if bit else I for M,bit in zip(letters,b))
                    for v,b in zip(c,product(range(2),repeat=n)))
            raw=make(1.)
            assert norm2(adj(raw)@raw-raw@adj(raw))>.001
            sm=make(t)
            test=adj(sm)@sm
            r=sqrt(np.trace(g@test@test).real)/norm2(raw@power(g))
            assert r<=1+tol
            worst=max(worst,r)
    print("weighted fourth moment 24 cases, maximum ratio %.8g"%worst)


if __name__=="__main__":
    P=exact()
    W,a=small(P)
    moments(a)
    selected(P)
    growing(W,a)
