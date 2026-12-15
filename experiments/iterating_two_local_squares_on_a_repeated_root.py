"""An oblique idempotent surviving the entire first cone on both sides.

Exact trace tests on the support. Two physical copies, all live subsets,
actual opening of two different Schmidt lists and both rounds of probes.
"""
from itertools import product
from math import sqrt
import numpy as np
import sympy as sp
from one_sided_lowerings_on_a_noncommuting_entangled_input import (
    adj, power, gram, check, norm2, eps)

I=np.eye(3)
A=I.copy()
B=I.copy()
A[1,0]=1
B[1:,0]=1
X0=np.array([I]+[np.outer(I[i],I[j]) for i,j in product([1,2],repeat=2)])
X=A@X0@np.linalg.inv(A)
Y=B@adj(X0)@np.linalg.inv(B)
S=np.array([A@d@B.T for d in (np.diag([1,0,0]),np.diag([0,1,1]))])
E=np.array([[0.,0.,0.],[0.,0.,-1.],[0.,0.,1.]])
H1=np.array([[0.,0.,0.],[0.,-1.,1.],[0.,1.,1.]])


def exact(M):
    return sp.Matrix(M.astype(int).tolist())


def columns(entries):
    return sp.Matrix.hstack(*(m.reshape(9,1) for m in entries))


def witness(V):
    v=V[1:,0]
    J=I.copy()
    J[0,0]=v@v/(1+v@v)
    J[1:,0]=J[0,1:]=-v
    J[1:,1:]=np.outer(v,v)
    return V@J@V.T


def cone(M,oblique,H,second):
    # The algebra has a real basis. The complex annihilator of M+M*
    # is a line, so the Hermitian annihilator has real dimension one.
    for F,mat,rank,free in [(H,M,2,1),(second,[I,oblique],1,6)]:
        U=[exact(x) for x in mat]
        K=sp.Matrix(F.tolist()).applyfunc(lambda x: sp.Rational(x).limit_denominator(1000))
        assert columns(U+[z.T for z in U]).rank()==9-free
        assert all(sp.trace(K*z)==0 for z in U)
        Q=sp.Matrix([[sp.trace(K*z.T*y) for y in U] for z in U])
        assert Q.is_positive_semidefinite and Q.rank()==rank
        kernel=[sum((b*x for b,x in zip(y,U)),sp.zeros(3)) for y in Q.nullspace()]
        W=columns([x.T*z for x in U for z in kernel])
        intersection=W.rank()+len(U)-W.row_join(columns(U)).rank()
        assert intersection==len(kernel)
        print("cone dimension bound",free,"form rank",rank,"forbidden",intersection)
        if rank==2:
            assert sp.trace(K*exact(oblique).T*exact(oblique))==0
            first=Q
        else:
            assert Q[1,1]==2
    return first


def orth(M,a):
    V=M@power(a)
    return np.linalg.inv(np.linalg.cholesky(gram(V,V))).conj()


def bases(a,b,rho):
    M=orth(X,a)
    def side(X,a):
        R=(M@X.reshape(5,9)).reshape(5,3,3)
        c=(R@power(a)).reshape(5,9)
        full=np.r_[c,np.linalg.qr(c.T,mode="complete")[0][:,5:].T]
        return full.reshape(9,3,3)@power(a,-.5)
    U,V=side(X,a),side(Y,b)
    K=np.einsum("ikjl,pij,qlk->pq",rho,U.conj(),V,optimize=True)
    check(K[:5],np.eye(9)[:5])
    check(K[:,:5],np.eye(9)[:,:5])
    def geom(T,a):
        return gram(T,power(a)@T@power(a))
    nu=np.linalg.norm((power(geom(U,a),-.5)@K@power(geom(V,b),-.5))[1:,1:],2)
    star=np.linalg.norm(K[5:,5:],2)
    assert 0<nu<1 and 0<star<1
    print("centered geometric %.9f unmatched %.9f"%(nu,star))
    return U,V,K,nu


def layer(M,a,basis,H,null):
    # basis columns give the current space in the common column metric.
    R=np.einsum("pij,pl->lij",M,basis)
    Q=gram(R,R@H)
    s,T=np.linalg.eigh(Q[1:,1:])
    assert sum(s<eps)==null-1 and min(s)>-eps
    G=np.eye(len(R),dtype=complex)
    G[1:,1:]=T
    R=np.einsum("pij,pl->lij",R,G)
    V=(R@power(a)).reshape(len(R),9).T
    check(adj(V)@V,np.eye(len(R)))
    inv=power(a,-.5)
    J=np.kron(I,(inv@H@inv).T)
    plane=adj(V)@J@V
    check(plane[:null],0.)
    # F must annihilate all V* ker(Q), even when ker(Q) isn't self-adjoint.
    rows=np.array([adj(u)@v for u in R for v in R[:null]])
    sys=np.r_[rows,R].transpose(0,2,1).reshape(-1,9)
    for j in range(null,len(R)):
        target=np.r_[np.zeros(len(rows)),np.eye(len(R))[j]]
        F=np.linalg.lstsq(sys,target,rcond=None)[0]
        check(sys@F,target)
        L=(inv@F.reshape(3,3)@inv).T
        N=adj(V)@np.kron(I,L)@V
        check(N[0],np.eye(len(R))[j])
        check(N[:,:null],0.)
        gamma=(1+np.linalg.norm(N,2)**2)/s[null-1]
        rest=gamma*(inv@H@inv).T-adj(L)@L
        c=max(1,1-np.linalg.eigvalsh(rest)[0])
        aux=power(c*I+rest)
        total=adj(V)@np.kron(I,adj(L)@L+adj(aux)@aux)@V
        assert np.linalg.eigvalsh(total-adj(N)@N-c*np.eye(len(R)))[0]>-eps
    t=basis@G[:,null:]
    return t@adj(t)


def make(M,E,r,s,seed):
    # First and second site both carry the hard direction. Mix in
    # different visible directions on the pair as well.
    F=.12*np.kron(I,E)+.09j*np.kron(E,I)+.03*np.kron(M[1],M[2])
    W=np.stack((power(np.eye(9)-adj(F)@F),F),axis=1)
    W=np.einsum("xhy,si->xhsyi",W,np.eye(s,r)).reshape(18*s,9*r)
    if s<r:
        keep=np.arange(9*r)%r<s
        W[:,~keep]=np.linalg.qr(W[:,keep],mode="complete")[0][:,9*s:9*r]
    rng=np.random.default_rng(seed)
    noise=rng.normal(size=(9*r,9*r))+1j*rng.normal(size=(9*r,9*r))
    t,V=np.linalg.eigh(noise+adj(noise))
    W=W@((V*np.exp(.0001j*t))@adj(V))
    check(adj(W)@W,np.eye(9*r))
    return W.reshape(9,2,s,9,r)


def expand(T,M,a,r):
    L=(M@a).conj()
    V=T.reshape(3,3,2,T.shape[2],3,3,-1)
    return np.einsum("pxy,qzt,xzhsytr->pqhsr",L,L,V,optimize=True)*np.sqrt(r)


def proj(P,f):
    return (P@f.reshape(len(P),-1)).reshape(f.shape)


def mass(P,f,g):
    return sum(norm2(v)-norm2(proj(np.kron(P,P),v)) for v in (f,g))


def live(T,M,a,x,y,P):
    # Compute the two full singleton budgets and each direction with the other
    # physically present as a spectator. No projection on the spectator.
    R=np.einsum("pij,pl->lij",M,np.linalg.eigh(P)[1][:,np.linalg.eigvalsh(P)>.5])
    V=T.reshape(3,3,2,len(y),3,3,-1)
    R=(R@a).conj()
    values=[]
    for j in [0,1]:
        W=V.transpose(j,1-j,2,3,4+j,5-j,6)
        A=np.einsum("pxy,xzhsytr->pzhstr",R,W)
        U=A.reshape(len(R),6*len(y),-1)
        init=np.kron(power(a),np.diag(np.sqrt(x)))
        term=np.kron(power(a),np.kron(np.eye(2),np.diag(np.sqrt(y))))
        values.append(np.trace(term@U@init@adj(U),axis1=1,axis2=2).sum().real)
        W=np.einsum("pzhstr,zt->phsr",A,a.conj())
        value=np.sum(abs(W)**2*np.sqrt(np.outer(y,x))[None,None])
        if j==0:
            full=value
        else:
            full+=value
    return np.r_[values,full]


def charges(P,a,b,rho):
    U,V,K,nu=bases(a,b,rho)
    eta,omega=np.array([.999,.001]),np.array([.999,.0001,.0009])
    T=make(X,E,2,3,43)
    L=make(Y,E.T,3,2,51)
    f=expand(T,U,a,eta)
    g=expand(L,V,b,omega).transpose(0,1,2,4,3)
    for v in [f,g]:
        check(norm2(v),1.)
    true=np.kron(P,P)
    e2=d=0.
    for j,s,r in product(range(2),range(3),range(2)):
        F=T[:,j,s,:,r]*sqrt(eta[r])
        G=L[:,j,r,:,s]*sqrt(omega[s])
        e2+=norm2(np.einsum("ai,iju->aju",F,true)-np.einsum("bj,iju->ibu",G,true))
        d+=np.trace(np.kron(a,a)@adj(F)@F).real+np.trace(np.kron(b,b)@adj(G)@G).real
        d-=2*(np.trace(np.kron(a,a)@F).conj()*np.trace(np.kron(b,b)@G)).real
    check(d,2-2*np.vdot(f[0,0],g[0,0]).real)
    Kg=proj(np.kron(K,K),g)
    check(e2,2-2*np.vdot(f,Kg).real)
    print("true and independent squared %.11f %.11f"%(e2,d))
    basis=np.eye(9,dtype=complex)[:,:5]
    u0=mass(basis@adj(basis),f,g)
    for j,(H,G,null) in enumerate([(witness(A),witness(B),3),(H1,-H1,1)]):
        P=layer(U,a,basis,H,null)
        Q=layer(V,b,basis,G,null)
        s,t=np.linalg.eigh(adj(basis)@(P+Q)@basis)
        gap=min(s[s>eps])
        dim=2 if j==0 else 1
        check(s[:dim],0.)
        assert s[dim]>eps
        u=mass(basis@adj(basis),f,g)
        C=basis@t[:,:dim]
        c0=np.eye(9)[:,0]
        check(C@adj(C)@c0,c0)
        if j==0:
            e=np.einsum("pij,ij->p",(U@a).conj(),E)
            check(C@adj(C)@e,e)
            e[0]=0
            assert norm2(e)>.05
            basis=np.column_stack((c0,e/sqrt(norm2(e))))
        else:
            basis=c0[:,None]
        w=mass(basis@adj(basis),f,g)
        marks=0.
        for D in [P,Q]:
            rates=np.sqrt(live(T,U,a,eta,omega,D)*live(L,V,b,omega,eta,D))
            singles=[]
            doubles=[]
            for z in [0,1]:
                pf=proj(D,f.swapaxes(0,z))
                ky=Kg.swapaxes(0,z)
                singles.append(abs(np.vdot(pf[:,0],ky[:,0])))
                doubles.append(abs(np.vdot(pf[:,1:],ky[:,1:])))
            assert np.min(rates[:2]-singles-np.array(doubles)/nu)>-eps
            assert sum(singles)<=rates[2]+eps
            pay=sum(singles+doubles)
            assert (1-nu)*pay<=(1-nu)*nu*sum(rates[:2])+(1-nu)**2*rates[2]+eps
            marks+=pay
        assert gap*(w-u)<=4*(u0+e2)+2*marks+eps
        print("round",j+1,"gap %.9f outside %.9f -> %.9f all marks %.9f"%(gap,u,w,marks))
    assert d<=e2+w+eps


def chain(r,diag,v,u):
    # Exact simultaneous constraints on paired rectangular blocks. Work in
    # orthonormal tail coordinates and keep the original two product vectors.
    D=sp.diag(*diag)
    v=sp.Matrix(v)
    u=sp.Matrix(u)
    left=right=sp.eye(r)
    trace=[]
    def restrict(M,N):
        L=sp.Matrix.hstack(*N.T.nullspace()).T if N.cols<r else sp.zeros(0,r)
        return L*M
    def ker(M,C):
        return M*sp.Matrix.hstack(*C.nullspace()) if C.rank()<M.cols else sp.zeros(r,0)
    while left.cols and right.cols:
        x=sp.Matrix.vstack(v.T*right,restrict(right,left))
        y=sp.Matrix.vstack(u.T*D.inv()*left,restrict(D.inv()*left,D*right))
        trace.append((left.cols,right.cols))
        if x.rank()+y.rank()==0:
            assert left.cols==right.cols
            P=left*(left.T*left).inv()*left.T
            Q=D*P.T*D.inv()
            assert Q==Q.T and P*v==sp.zeros(r,1) and Q*u==sp.zeros(r,1)
            return trace,True
        left,right=ker(left,y),ker(right,x)
    return trace,False


def embedded():
    # Check rectangular coordinates even if one or both attached vectors
    # lie inside their Schmidt spaces. Use complex nonorthogonal vectors.
    r=4
    D=np.diag([1.,2.,3.,4.])
    for x,y in product([0,1],repeat=2):
        p=np.r_[np.ones(x),[1.,.5j,1.3,-.3]]
        q=np.r_[np.ones(y),[1.j,.5,1.1,-.6]]
        P=np.pad(D,((x,0),(y,0)))
        T=[P,np.outer(p,q)]
        a,b=r+x,r+y
        def units(n):
            return np.eye(n*n).reshape(n*n,n,n)
        maps=np.column_stack([np.hstack([(Z@d).ravel() for d in T]) for Z in units(a)]
              +[np.hstack([(-d@Z.T).ravel() for d in T]) for Z in units(b)])
        assert a*a+b*b-np.linalg.matrix_rank(maps)==1+(r-1+x)*(r-1+y)
        left=np.eye(r) if y else np.linalg.qr((q@np.linalg.inv(D)).conj()[:,None],
                                                  mode="complete")[0][:,1:]
        right=np.eye(r) if x else np.linalg.qr(p[:,None],mode="complete")[0][:,1:]
        for l,v in product(left.T,right.T):
            M=np.outer(l,v.conj())
            N=D@M.T@np.linalg.inv(D)
            def extend(P,u,z):
                U=np.pad(P.astype(complex),((z,0),(z,0)))
                if z:
                    U[1:,0]=-P@u[1:]
                return U
            L,R=extend(M,p,x),extend(N,q,y)
            for d in T:
                check(L@d,d@R.T)
        print("support",a,b,"paired dimension",1+left.shape[1]*right.shape[1])


def exact_chains():
    for r in range(2,13):
        diag=list(range(1,r+1))
        trace,bit=chain(r,diag,[1]*r,[0]*r)
        assert not bit and len(trace)==2*r-1
        assert all(x+y==2*r-j for j,(x,y) in enumerate(trace))
        bad,bit=chain(r,diag,[1]*(r-1)+[0],[0]*r)
        assert bit and bad[-1]==(1,1)
        repeated,bit=chain(r,[1]*r,[1]*r,[0]*r)
        assert bit and repeated[-1]==(r-1,r-1)
    print("one attachment, r=12",trace,"missing",bad[-1],"flat",repeated[-1])
    assert chain(2,[1,1],[1,0],[1,1])==([(2,2),(1,1)],False)


def main():
    exact_chains()
    embedded()
    check(X[:,None]@S,S@Y.transpose(0,2,1)[:,None])
    for z in (E,E.T):
        check(z@z,z)
        assert norm2(z-z.T)>1
    F=cone(X,E,witness(A),H1)
    G=cone(Y,E.T,witness(B),-H1)
    assert (F+G).rank()==3
    print("first joint rank", (F+G).rank(), "out of five")
    W=S.reshape(2,9).T@np.array([[1.,.4j],[.12,1.]])
    W/=sqrt(norm2(W))
    rho=(W@adj(W)).reshape(3,3,3,3)
    assert np.linalg.eigvalsh(rho.transpose(0,3,2,1).reshape(9,9))[0]<-.01
    a,b=rho.trace(axis1=1,axis2=3),rho.trace(axis1=0,axis2=2)
    charges(W.reshape(3,3,2),a,b,rho)


if __name__=="__main__":
    main()
