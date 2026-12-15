"""Two different missing directions in the seven-dimensional matched algebra.

Extend the resource and spectator test in the one-sided calculation at both
ends. A different Gram basis is required in each orientation.
"""
from itertools import product
from math import sqrt
import numpy as np
from one_sided_lowerings_on_a_noncommuting_entangled_input import (
    stack, gram, adj, power, norm2, check, eps)

D = 5
I = np.eye(D)
L = 7

def mats(p):
    A=np.eye(5)
    A[3,p]=1
    A[3:,2]=1
    return A


A,B=mats(1),mats(0)
diag=[np.eye(5),np.diag([0,1,2,3,3])]
S=np.array([A@d@B.T for d in diag])
R=[I, np.diag(I[0]), np.diag(I[1]),
   *[np.outer(I[i],I[j]) for i,j in product([3,4],repeat=2)]]


def trial(V,trans):
    G=V.T@V
    L=-G.copy()
    L[3:,3:]=G[3:,:3]@G[:3,3:]
    for i in range(3):
        L[i,i]=sum(G[i,j]**2 for j in range(5) if i!=j)/G[i,i]
    H=V@L@V.T
    X=np.array([V@(x.T if trans else x)@np.linalg.inv(V) for x in R])
    assert np.max(abs(np.trace(H@X,axis1=-2,axis2=-1)))<1.e-9
    F=gram(X,X@H)
    return X,H,F


XA,H,F=trial(A,False)
YB,K,G=trial(B,True)


def bases(rho,a,b,X,Y):
    # First L rows are paired exactly. Complete independently on each side.
    n=D*D
    x0=X@power(a)
    lower=np.linalg.cholesky(gram(x0,x0))
    M=np.linalg.inv(lower).conj()
    def complete(X,a):
        P = M@X.reshape(L,-1)
        check(P[0],I.ravel())
        V=P.reshape(-1,D,D)@power(a)
        q=np.linalg.qr(V.reshape(L,-1).T,mode="complete")[0]
        full=np.concatenate((V,q[:,L:].T.reshape(-1,D,D)))
        check(gram(full,full),np.eye(n))
        W=full@power(a,-.5)
        return W,gram(W,power(a)@W@power(a))
    X,g=complete(X,a)
    Y,h=complete(Y,b)
    K=np.einsum("ikjl,pij,qlk->pq",rho,X.conj(),Y,optimize=True)
    check(K[:L],np.eye(n)[:L])
    check(K[:,:L],np.eye(n)[:,:L])
    star=np.linalg.norm(K[L:,L:],2)
    assert star<.999999
    geo=power(g,-.5)@K@power(h,-.5)
    nu=np.linalg.norm(geo[1:,1:],2)
    assert 0<nu<1
    print("unmatched norm %.8f geometric %.8f mixed block %.8f" %
          (star,nu,sqrt(norm2(g[:L,L:]))))
    return X,Y,K,nu,star


def lowerings(X,a,H):
    M=X[:L]
    V=(M@power(a)).reshape(L,D*D).T
    z=power(a,-.5)
    H0=(z@H@z).T
    Q=adj(V)@np.kron(I,H0)@V
    check(Q[:2],0.)
    low=np.linalg.eigvalsh(Q[2:,2:])[0]
    assert low>0
    system=np.concatenate((M.conj(),M[1:].transpose(0,2,1))).reshape(-1,D*D)
    outside=[]
    for i in range(2,L):
        target=np.r_[np.zeros(L),np.eye(L-1)[i-1]]
        F=np.linalg.lstsq(system,target,rcond=None)[0]
        check(system@F,target)
        L0=(z@F.reshape(D,D)@z).T
        N=adj(V)@np.kron(I,L0)@V
        check(N[:,:2],0.)
        check(N[0],np.eye(len(M))[i])
        R=(1+np.linalg.norm(N,2)**2)/low
        W=R*H0-adj(L0)@L0
        c=1.-np.linalg.eigvalsh(W)[0]
        Q1=power(c*I+W)
        missing=adj(V)@np.kron(I,adj(L0)@L0)@V-adj(N)@N
        outside.append(np.linalg.eigvalsh(missing-missing[0,0]*np.eye(L))[0])
        corrected=missing+adj(V)@np.kron(I,adj(Q1)@Q1)@V-c*np.eye(L)
        assert np.linalg.eigvalsh(corrected)[0]>-eps
        yield L0,Q1,c
    print("least uncorrected outside eigenvalue %.8f"%min(outside))



def make(X,Y,skew,seed):
    rng=np.random.default_rng(seed)
    eta,om=(np.array([.999,.001]),np.array([.999,.0001,.0009])) if skew else (
             np.array([.7,.3]),np.array([.7,.3]))
    def target(M):
        return (np.kron(M[1]+.3j*M[4],I)+np.kron(I,M[2]-.4j*M[5])
                +(.25-.2j)*np.kron(M[4],M[5]))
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
    matched=np.array([stack(z) for z in product(M[:L],repeat=n)])
    root=stack([power(a)]*n)
    vec=matched@root
    coef=np.einsum("pxy,xoyi->poi",(vec@root).conj(),V,optimize=True)
    value=0.
    err=[]
    xhalf=power(x)
    real=np.einsum("xoyi,yz,ik->xozk",V,root,xhalf,optimize=True)
    C=coef@xhalf
    fit=np.einsum("pxy,poi->xoyi",vec,C,optimize=True)
    for i in range(2,L):
        idx=[i*L**j for j in range(n)]
        A=coef[idx]
        G=sum(np.trace(power(y)@v@xhalf@adj(v)).real for v in A)
        value+=G
        if actions is None:
            continue
        L0,Q,c=actions[i-2]
        B=A.conj()
        K=sum(adj(b)@b for b in B)
        assert np.linalg.norm(K,2)<1+eps
        # Common unexcited ancilla, independent orthogonal output for each Q.
        def terms(F):
            return [np.kron(stack(F if j==t else I for t in range(n)),B[n-1-j])
                    for j in range(n)]
        Z=[sum(terms(L0))]+terms(Q)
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


def run(P,a,b,paired,operators,inputs):
    X,Y,K,nu,star=paired
    T,U,x,y=inputs
    f=expand(T,X,a)*np.sqrt(x)
    g=(expand(U,Y,b)*np.sqrt(y)).transpose(0,1,2,4,3)
    check(norm2(f),1.)
    check(norm2(g),1.)
    product_overlap=np.vdot(f[0,0],g[0,0]).real
    KG=np.einsum("ab,cd,bdhij->achij",K,K,g,optimize=True)
    e2=2-2*np.vdot(f,KG).real
    actual=np.kron(P,P)
    e_direct=0.
    d_direct=0.
    a0,b0=np.kron(a,a),np.kron(b,b)
    for h,r,s in product(range(2),range(len(x)),range(len(y))):
        t=T[:,h,s,:,r]*sqrt(x[r])
        u=U[:,h,r,:,s]*sqrt(y[s])
        diff=np.einsum("ji,iku->jku",t,actual,optimize=True) - np.einsum(
              "ji,kiu->kju",u,actual,optimize=True)
        e_direct+=norm2(diff)
        d_direct+=np.trace(a0@adj(t)@t).real+np.trace(b0@adj(u)@u).real
        d_direct-=2*(np.trace(a0@t).conj()*np.trace(b0@u)).real
    check(e_direct,e2)
    u1=abs(np.vdot(f[2:L,0],KG[2:L,0]))
    u2=abs(np.vdot(f[0,2:L],KG[0,2:L]))
    u12=abs(np.vdot(f[2:L,1:],KG[2:L,1:]))
    full=norm2(f[L:])+norm2(g[L:])+norm2(f[:,L:])+norm2(g[:,L:])
    assert full<=2*e2/(1-star)+eps
    stats=[]
    for J,need in (([0],u1+u12/nu),([1],u2),([0,1],u1+u2)):
        r,z=live(T,X,a,J,x,y,operators[0])
        s,w=live(U,Y,b,J,y,x,operators[1])
        assert need<=sqrt(r*s)+eps
        stats.append((r,s,z,w))
    avg=(1-nu)*nu*sum(sqrt(r*s) for r,s,_,_ in stats[:2])+(1-nu)**2*sqrt(stats[2][0]*stats[2][1])
    assert (1-nu)*(u1+u2+u12)<=avg+eps
    print("ranks",len(x),len(y),"true and independent squared",e2,2-2*product_overlap,
          "singleton maxima",np.max(stats,axis=0))
    e2ind=2-2*product_overlap
    check(d_direct,e2ind)
    # Direct projection on matched words only. For the two-site
    # support the first coordinate is always the designated one.
    projected=sum(norm2(z[2:L,:L])+norm2(z[0,2:L]) for z in (f,g))
    matched=sum(norm2(z[:L,:L])-norm2(z[0,0]) for z in (f,g))
    omitted=2-sum(norm2(z[:L,:L]) for z in (f,g))
    assert omitted<=e2/(1-star)+eps
    assert projected<=e2+2*(u1+u2+u12)+omitted+eps
    return u1+u2+u12,e2,e2ind,projected,matched


def prior_probe():
    # Resource on r of rank two vs rank one on s. One side
    # releases its half unchanged. The other prepares that pair.
    p=np.array([.7,.3])
    v=np.diag(np.sqrt(p))
    proj=np.diag([1.,0.])
    w=v@proj
    best=np.vdot(v,w)/norm2(v)
    check(norm2(w-best*v),p.prod())
    # Transport within a shared pair need not be contractive either.
    q=np.ones((2,2))/2
    T=v@q.T@np.linalg.inv(v)
    check(T@v,v@q.T)
    assert np.linalg.norm(T,2)>1 and norm2(T-adj(T))>.1
    print("Wrong prior residual",norm2(w-best*v),"tilted norm",np.linalg.norm(T,2))


def main():
    prior_probe()
    for X,k in [(F,5),(G,5),(F+G,6)]:
        assert np.linalg.matrix_rank(X)==k
        print("Eigenvalues",np.linalg.eigvalsh(X))
    check(XA[:,None]@S,S@YB.transpose(0,2,1)[:,None])
    assert norm2(XA[4]@XA[5]-XA[5]@XA[4])>1
    check([np.linalg.matrix_rank(S[1]-i*S[0]) for i in range(4)],np.array([4,4,4,3]))
    check(F[:,1],0.)
    check(G[:,2],0.)
    W = S.reshape(2,25).T@np.array([[1.,.36j],[.12,1.]])
    W /= sqrt(norm2(W))
    rho=(W@adj(W)).reshape(D,D,D,D)
    a,b=rho.trace(axis1=1,axis2=3), rho.trace(axis1=0,axis2=2)
    P=W.reshape(D,D,2)
    l=bases(rho,a,b,XA,YB)
    p=[0,2,1,3,4,5,6]
    r=bases(rho,a,b,XA[p],YB[p])
    XL,XR=l[0],r[0]
    c=abs(np.trace(a@adj(XL[1])@XR[1]))
    assert c<1.
    # Wrongly paying the same projection twice loses the left
    # central direction. Correcting the right projection rescues it.
    M=gram(XR[1:L]@power(a),XL[1:L]@power(a))
    first=np.diag(np.r_[0.,np.ones(L-2)])
    joint=first+adj(M)@first@M
    check(np.linalg.eigvalsh(joint)[0],1-c)
    check(first[0,0],0.)
    check(joint[0,0],1-c*c)
    print("Gap",1-c,"on missed central ray",joint[0,0].real)
    ll=list(lowerings(XL,a,H))
    rr=list(lowerings(r[1],b,K))
    for skew in (False,True):
        inputs=make(XA,YB,skew,71)
        u,e,d,z,m=run(P,a,b,l,(ll,None),inputs)
        v,e1,d1,w,m1=run(P,a,b,r,(None,rr),inputs)
        check([e,d],np.array([e1,d1]))
        check(m,m1)
        assert (1-c)*m<=z+w+eps
        print("Two marked overlaps",u,v,"paired masses",z,w,"total",m)
        miss=e/(1-l[-1])
        assert d<=e+miss+2*(u+v+e+miss)/(1-c)+eps


if __name__=="__main__":
    main()
