"""A left-only square witness, unequal Schmidt data and an entangled support."""
from itertools import product
from math import sqrt
import numpy as np
from where_the_first_purified_memory_copy_changes import stack

D = 8
I = np.eye(D)
eps = 5.e-8


def adj(z):
    return z.conj().swapaxes(-1,-2)


def norm2(z):
    return np.vdot(z,z).real


def check(a,b):
    assert np.max(abs(a-b)) < eps, np.max(abs(a-b))


def power(a,p=.5):
    s,u = np.linalg.eigh(a)
    assert s[0] > -eps and (p > 0 or s[0] > 1.e-10)
    return (u*np.maximum(0,s)**p)@adj(u)


def length_two():
    words = ["","0","1","00","01","10","11"]
    def split(w):
        return sum(np.kron(I[words.index(w[:i])],I[words.index(w[i:])])
                   for i in range(len(w)+1))
    S = np.column_stack([split(w) for w in words]+[np.kron(I[0]+I[7],I[7])])
    v = np.array([1,1j,.3,-1,.2j,.7,1,0])
    C = I+.3*np.outer(v,v.conj())
    P = S@power(C)
    P /= sqrt(norm2(P))
    rho = (P@adj(P)).reshape(D,D,D,D)
    a,b = rho.trace(axis1=1,axis2=3),rho.trace(axis1=0,axis2=2)
    low = np.linalg.eigvalsh(rho.transpose(0,3,2,1).reshape(64,64))[0]
    assert low < -.05
    def op(l):
        out=[I]
        for u in words[1:]:
            V = np.zeros_like(I)
            V[:7,:7]=np.array([[(x+u if l else u+x)==y for y in words] for x in words])
            out.append(V)
        out.append(np.outer(I[7]+I[0]*int(l),I[7]))
        return np.array(out)
    X,Y = op(True),op(False)
    for L,R in zip(X,Y):
        check((np.kron(L,I)-np.kron(I,R))@S, 0.)
    check(norm2(X[1]@X[2]-X[2]@X[1]), 2.)
    for V,k in ((X,15),(Y,14)):
        assert np.linalg.matrix_rank(np.concatenate((V,adj(V))).reshape(-1,64))==k
    # Orthogonal on the right only.
    check(Y[7]@adj(Y[7]),Y[7])
    check(norm2(X[7]-adj(X[7])),2.)
    # A nonscalar exact Kraus column obstructs the witness on the right.
    T=Y[7]/2
    V=np.linalg.inv(I+T)
    Z=[(I-T)@V,Y[7]@V,Y[7]@V]
    check(sum(adj(x)@x for x in Z),I)
    # Matching operators do not give a trace-preserving column on the left.
    T=X[7]/2
    V=np.linalg.inv(I+T)
    Z=[(I-T)@V,X[7]@V,X[7]@V]
    defect=sum(adj(x)@x for x in Z)-I
    assert np.linalg.norm(defect,2)>1
    print("matched Cayley defect",np.linalg.eigvalsh(defect)[-1])
    H = np.diag([-7.]+[1.]*7)
    H[0,7]=H[7,0]=-1.
    check((X@H).trace(axis1=1,axis2=2),0.)
    G = np.einsum("gxy,hxz,zy->gh", X.conj(), X, H)
    check(G,np.diag([0.,3.,3.,1.,1.,1.,1.,2.]))
    V = np.linalg.qr(X.reshape(D,-1).T)[0]
    z=(a@X[1]@np.linalg.inv(a)).reshape(-1)
    dist=sqrt(norm2(z-V@(adj(V)@z)))
    assert dist>.1
    print("Partial transpose minimum %.8f, modular residual %.8f"%(low,dist))
    print("Witness",G.diagonal(),"intersection dimensions 1 and 2")
    return P.reshape(D,D,D),rho,a,b,X,Y,H


def gram(V,W):
    return V.conj().reshape(len(V),-1)@W.reshape(len(W),-1).T


def bases(rho,a,b,X,Y):
    # First D rows are paired exactly. Complete independently on each side.
    n=D*D
    x0=X@power(a)
    L=np.linalg.cholesky(gram(x0,x0))
    M=np.linalg.inv(L).conj()
    def complete(X,a):
        P = M@X.reshape(D,-1)
        check(P[0],I.ravel())
        V=P.reshape(-1,D,D)@power(a)
        q=np.linalg.qr(V.reshape(D,-1).T,mode="complete")[0]
        full=np.concatenate((V,q[:,D:].T.reshape(-1,D,D)))
        check(gram(full,full),np.eye(n))
        W=full@power(a,-.5)
        return W,gram(W,power(a)@W@power(a))
    X,g=complete(X,a)
    Y,h=complete(Y,b)
    K=np.einsum("ikjl,pij,qlk->pq",rho,X.conj(),Y,optimize=True)
    check(K[:D],np.eye(n)[:D])
    check(K[:,:D],np.eye(n)[:,:D])
    star=np.linalg.norm(K[D:,D:],2)
    assert star<.999999
    geo=power(g,-.5)@K@power(h,-.5)
    nu=np.linalg.norm(geo[1:,1:],2)
    assert 0<nu<1
    print("unmatched norm %.8f geometric %.8f mixed block %.8f" %
          (star,nu,sqrt(norm2(g[:D,D:]))))
    return X,Y,K,nu,star


def lowerings(X,a,H):
    M=X[:D]
    V=(M@power(a)).reshape(D,D*D).T
    z=power(a,-.5)
    H0=(z@H@z).T
    Q=adj(V)@np.kron(I,H0)@V
    check(Q[0],0.)
    low=np.linalg.eigvalsh(Q[1:,1:])[0]
    assert low>0
    system=np.concatenate((M.conj(),M[1:].transpose(0,2,1))).reshape(-1,D*D)
    outside=[]
    for i in range(1,D):
        target=np.r_[np.zeros(D),np.eye(D-1)[i-1]]
        F=np.linalg.lstsq(system,target,rcond=None)[0]
        check(system@F,target)
        L=(z@F.reshape(D,D)@z).T
        N=adj(V)@np.kron(I,L)@V
        check(N[:,0],0.)
        check(N[0],I[i])
        R=(1+np.linalg.norm(N,2)**2)/low
        W=R*H0-adj(L)@L
        c=1.-np.linalg.eigvalsh(W)[0]
        Q1=power(c*I+W)
        missing=adj(V)@np.kron(I,adj(L)@L)@V-adj(N)@N
        outside.append(np.linalg.eigvalsh(missing-missing[0,0]*I)[0])
        corrected=missing+adj(V)@np.kron(I,adj(Q1)@Q1)@V-c*I
        assert np.linalg.eigvalsh(corrected)[0]>-eps
        yield L,Q1,c
    print("least uncorrected outside eigenvalue %.8f"%min(outside))
    assert min(outside)<-.01


def make(X,Y,skew,seed):
    rng=np.random.default_rng(seed)
    eta,om=(np.array([.999,.001]),np.array([.999,.0001,.0009])) if skew else (
             np.array([.7,.3]),np.array([.7,.3]))
    def target(M):
        return (np.kron(M[1]+.3j*M[7],I)+np.kron(I,M[2])
                +(.25-.2j)*np.kron(M[1],M[2]))
    dx=D*D
    A,B=target(X),target(Y)
    scale=.39/max(np.linalg.norm(A,2),np.linalg.norm(B,2))

    def iso(X,r,s):
        f=X*scale
        base=np.stack((power(np.eye(dx)-adj(f)@f),f),axis=1)
        V=np.einsum("xhy,si->xhsyi",base,np.eye(s,r)).reshape(dx*2*s,-1)
        if r>s:
            valid=np.arange(dx*r)%r<s
            V[:,~valid]=np.linalg.qr(V[:,valid],mode="complete")[0][:,dx*s:dx*r]
        if skew:
            noise=rng.normal(size=(dx*r,dx*r))+1j*rng.normal(size=(dx*r,dx*r))
            lam,Q=np.linalg.eigh(noise+adj(noise))
            V=V@((Q*np.exp(1.e-4j*lam))@adj(Q))
        check(adj(V)@V,np.eye(dx*r))
        return V.reshape(dx,2,s,dx,r)
    return iso(A,len(eta),len(om)),iso(B,len(om),len(eta)),eta,om


def expand(T,M,a):
    V=T.reshape(D,D,2,T.shape[2],D,D,-1)
    W=(M@a).conj()
    return np.einsum("pxy,qzt,xzhsytr->pqhsr",W,W,V,optimize=True)


def live(T,M,a,J,eta,om,actions=None):
    # The spectator density need not be diagonal in this basis.
    n=len(J)
    d=D**n
    if n==1:
        j=J[0]
        p=T.reshape(D,D,2,len(om),D,D,len(eta))
        V=p.transpose(j,2,1-j,3,4+j,5-j,6).reshape(d,2*D*len(om),d,-1)
        x=np.kron(a,np.diag(eta))
        y=np.kron(np.eye(2),np.kron(a,np.diag(om)))
    else:
        V=T.reshape(d,2*len(om),d,-1)
        x=np.diag(eta)
        y=np.kron(np.eye(2),np.diag(om))
    matched=np.array([stack(z) for z in product(M[:D],repeat=n)])
    root=stack([power(a)]*n)
    vec=matched@root
    coef=np.einsum("pxy,xoyi->poi",(vec@root).conj(),V,optimize=True)
    value=0.
    err=[]
    xhalf=power(x)
    real=np.einsum("xoyi,yz,ik->xozk",V,root,xhalf,optimize=True)
    C=coef@xhalf
    fit=np.einsum("pxy,poi->xoyi",vec,C,optimize=True)
    for i in range(1,D):
        idx=[i*D**j for j in range(n)]
        A=coef[idx]
        G=sum(np.trace(power(y)@v@xhalf@adj(v)).real for v in A)
        value+=G
        if actions is None:
            continue
        L,Q,c=actions[i-1]
        B=A.conj()
        K=sum(adj(b)@b for b in B)
        assert np.linalg.norm(K,2)<1+eps
        # Common unexcited ancilla, independent orthogonal output for each Q.
        def terms(F):
            return [np.kron(stack(F if j==t else I for t in range(n)),B[n-1-j])
                    for j in range(n)]
        Z=[sum(terms(L))]+terms(Q)
        def response(A):
            return sum(norm2(A.reshape(-1,d*len(x))@R.T) for R in Z)
        xi=response(real)
        th=response(fit)
        check(xi,c*np.trace(x.T@K).real)
        vacuum=sum(C[j]@b.T for j,b in zip(idx,B))
        check(np.trace(power(y)@vacuum),G)
        base=c*norm2(fit.reshape(-1,len(x))@power(K).T)
        assert th>=base+norm2(vacuum)-eps
        assert 2*norm2(vacuum)>=G**2-eps
        err.append(th-base)
    return value,max(err,default=0.)


def run(skew,P,a,b,X,Y,K,nu,star,operators):
    T,U,x,y=make(X,Y,skew,71)
    f=expand(T,X,a)*np.sqrt(x)
    g=(expand(U,Y,b)*np.sqrt(y)).transpose(0,1,2,4,3)
    check(norm2(f),1.)
    check(norm2(g),1.)
    product_overlap=np.vdot(f[0,0],g[0,0]).real
    KG=np.einsum("ab,cd,bdhij->achij",K,K,g,optimize=True)
    e2=2-2*np.vdot(f,KG).real
    actual=np.kron(P,P)
    e_direct=0.
    for h,r,s in product(range(2),range(len(x)),range(len(y))):
        t=T[:,h,s,:,r]*sqrt(x[r])
        u=U[:,h,r,:,s]*sqrt(y[s])
        diff=np.einsum("ji,iku->jku",t,actual,optimize=True) - np.einsum(
              "ji,kiu->kju",u,actual,optimize=True)
        e_direct+=norm2(diff)
    check(e_direct,e2)
    u1=abs(np.vdot(f[1:D,0],KG[1:D,0]))
    u2=abs(np.vdot(f[0,1:D],KG[0,1:D]))
    u12=abs(np.vdot(f[1:D,1:],KG[1:D,1:]))
    full=norm2(f[D:])+norm2(g[D:])+norm2(f[:,D:])+norm2(g[:,D:])
    assert full<=2*e2/(1-star)+eps
    stats=[]
    for J,need in (([0],u1+u12/nu),([1],u2),([0,1],u1+u2)):
        r,z=live(T,X,a,J,x,y,operators)
        s,_=live(U,Y,b,J,y,x)
        assert need<=sqrt(r*s)+eps
        stats.append((r,s,z))
    avg=(1-nu)*nu*sum(sqrt(r*s) for r,s,_ in stats[:2])+(1-nu)**2*sqrt(stats[2][0]*stats[2][1])
    assert (1-nu)*(u1+u2+u12)<=avg+eps
    print("skew",skew,"true and independent squared",e2,2-2*product_overlap,
          "singleton maxima",np.max(stats,axis=0))


def growing(X,Y,a,b,rho):
    # Both uncentered lowering matrices are partial isometries. For the
    # blank block their two projection counts have a classical joint law.
    A,B=X[1],Y[1]
    F,G=adj(A)@A,adj(B)@B
    check(F@F,F)
    check(G@G,G)
    m=np.trace(a@F).real
    check(np.trace(b@G),m)
    t=np.trace(a@A)
    check(np.trace(b@B),t)
    joint=np.array([[np.trace(rho.reshape(64,64)@np.kron(P,Q)).real
                     for Q in (I-G,G)] for P in (I-F,F)])
    check(joint.sum(0),[1-m,m])
    check(joint.sum(1),[1-m,m])
    alpha=.5
    answer=2*alpha*(m-abs(t)**2)
    assert answer>.15
    q=np.ones((1,1))
    for n in range(1,129):
        p=np.zeros((n+1,n+1))
        for x,y in product((0,1),repeat=2):
            p[x:x+n,y:y+n]+=joint[x,y]*q
        q=p
        if n in (1,2,16,128):
            check(q.sum(),1.)
            v=np.sqrt(1-alpha*np.arange(n+1)/n)
            errs=(v[:,None]-v)**2
            real=(errs*q).sum()
            indep=(errs*np.outer(q.sum(1),q.sum(0))).sum()+answer
            assert real <= alpha**2/(4*(1-alpha)*n)+eps
            print("wire %d, e² %.10g d %.10g lower %.10g"%(n+1,real,indep,answer))


if __name__=="__main__":
    P,rho,a,b,X,Y,H=length_two()
    growing(X,Y,a,b,rho)
    X,Y,K,nu,star=bases(rho,a,b,X,Y)
    operators=list(lowerings(X,a,H))
    for skew in (False,True):
        run(skew,P,a,b,X,Y,K,nu,star,operators)
