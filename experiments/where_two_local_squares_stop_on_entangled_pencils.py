"""Exact algebra checks on a regular pencil and opposite minimal indices."""
from itertools import product
from math import sqrt
import sympy as s
import numpy as np
from one_sided_lowerings_on_a_noncommuting_entangled_input import (
    norm2, power, adj, check, stack)

def col(n,i):
    return s.eye(n)[:,i]


def match(P):
    n=P[0].rows
    a=[s.eye(n*n)[:,i].reshape(n,n) for i in range(n*n)]
    M=s.Matrix.hstack(*[s.Matrix.vstack(*[(z*U).reshape(n*n,1) for U in P]) for z in a],
                      *[s.Matrix.vstack(*[(-U*z.T).reshape(n*n,1) for U in P]) for z in a])
    return [(v[:n*n,:].reshape(n,n),v[n*n:,:].reshape(n,n)) for v in M.nullspace()]


def vecs(L):
    return s.Matrix.hstack(*(v.reshape(v.rows*v.cols,1) for v in L))


def projections(M):
    # Rational pencil. Test symmetric and skew parts separately.
    return tuple(len(M)-vecs([s.diag(X+a*X.T,Y+a*Y.T) for X,Y in M]).rank()
                 for a in (-1,1))


def form(H,X):
    return s.Matrix([[s.trace(H*x.T*y) for y in X] for x in X])


def regular():
    def graph(p,q):
        S=s.diag(*p)
        T=s.diag(*q)
        return s.Matrix.vstack(s.eye(2).row_join(S),s.zeros(2).row_join(T))
    def witness(D,i):
        e,f=D[:,i],D[:,i+2]
        return e*e.T+f*f.T-(e*f.T+f*e.T)/(e.T*f)[0]
    A=graph([s.Rational(4,5),s.Rational(5,13)],[s.Rational(3,5),s.Rational(12,13)])
    B=graph([s.Rational(12,13),s.Rational(3,5)],[s.Rational(5,13),s.Rational(4,5)])
    for R in [s.eye(2),s.Matrix([[3,4],[-4,3]])/5]:
        P=[A[:,k:k+2]*(B[:,k:k+2]*R).T for k in (0,2)]
        M=match(P)
        assert len(M)==8
        Q=[]
        for i,D in enumerate([A,B]):
            X=[v[i] for v in M]
            assert vecs(X+[x.T for x in X]).rank()==14
            top=form(witness(D,0),X)
            low=form(witness(D,1),X)
            assert top.is_positive_semidefinite and top.rank()==3
            assert not low.is_positive_semidefinite
            Q.append(top)
        F=Q[0]+Q[1]
        assert F.rank()==5
        X=[sum((c[i]*z[0] for i,z in enumerate(M)),s.zeros(4)) for c in F.nullspace()]
        if R==s.eye(2):
            assert projections(M)==(2,0)
            print("aligned",projections(M),"common projector")
            continue
        assert projections(M)==(1,0)
        J=s.Matrix([[-4,3],[3,4]])
        H=A*s.diag(J,J)*A.T
        assert all(s.trace(H*x)==0 for x in X)
        G=form(H,X)
        assert G.is_positive_semidefinite and G.rank()==2
        print("rotated ranks",Q[0].rank(),Q[1].rank(),F.rank(),G.rank(),
              "Hermitian",projections(M))


def exact():
    u,x,y=[col(3,i) for i in range(3)]
    L=[u*x.T+x*u.T+u*u.T,u*y.T+y*u.T]
    for k in [0,1]:
        P=[L[0]-(1-k)*u*u.T,L[1]]
        M=match(P)
        assert len(M)==4 and projections(M)==(2-k,0)
        print("shear",k,"paired dimensions",len(M),projections(M))
        for j in [0,1]:
            C=[u*u.T,(s.eye(3)-u*u.T)/s.sqrt(2),u*x.T/s.sqrt(2),u*y.T/s.sqrt(2)]
            assert sum((z.T*z for z in C),s.zeros(3))==s.eye(3)
            assert vecs(C+[v[j] for v in M]).rank()==4
        H=s.diag(-1,s.Rational(1,2),s.Rational(1,2))
        A,B=[form(H,[v[j] for v in M]) for j in [0,1]]
        assert not A.is_positive_semidefinite and not B.is_positive_semidefinite
        assert (A+B).is_positive_semidefinite and (A+B).rank()==2+k
    # A single finite Jordan block.
    for P in [[s.eye(3),u*x.T+x*y.T]]:
        M=match(P)
        assert len(M)==3 and projections(M)==(1,0)
        H=s.diag(-2,1,1)
        Q=form(H,[z[0] for z in M])
        assert Q.rank()==2 and Q.is_positive_semidefinite
        print("nilpotent rank",Q.rank())
    return np.array([np.array(p,dtype=float) for p in L])


def powers(P):
    e=np.eye(3)
    q=np.outer(e[0],e[0])
    U=np.array([q,(np.eye(3)-q)/sqrt(2),np.outer(e[0],e[1])/sqrt(2),
                np.outer(e[0],e[2])/sqrt(2)])
    for n in [1,2,3,4]:
        m=3**n
        rng=np.random.default_rng(3+n)
        coeff=rng.normal(size=2**n)+1j*rng.normal(size=2**n)
        ray=sum(t*stack(blocks) for t,blocks in zip(coeff,product(P,repeat=n)))
        A,d,V=np.linalg.svd(ray,full_matrices=False)
        assert sum(d>1.e-9)>=2**n
        for basis in [A[:,d>1.e-9],V.T[:,d>1.e-9]]:
            # One nontrivial slot in a complete column also suffices.
            for j in range(n):
                C=np.array([stack(X if i==j else np.eye(3) for i in range(n)) for X in U])
                M=adj(basis)@C@basis
                check(basis@M,C@basis)
                check(sum(adj(M)@M),np.eye(M.shape[-1]))
                assert np.linalg.matrix_rank(M[0],tol=1.e-9) in range(1,M.shape[-1])
        print("entangled ray",n,"rank",sum(d>1.e-9))


def wire(P):
    # Genuine qubit placements with perturbed Schmidt lists of ranks 2,3.
    W=P.reshape(2,9).T@np.array([[1.,.17j],[.3,1.]])
    W/=sqrt(norm2(W))
    W=W.reshape(3,3,2)
    a=np.einsum("iju,kju->ik",W,W.conj())
    check(a,np.einsum("iju,iku->jk",W,W.conj()))
    q=np.eye(3)
    D=np.outer(q[0],q[2])
    f=.22*np.kron(D,q)+.18j*np.kron(q,D)+.13*np.kron(D,D)
    base=np.stack((power(np.eye(9)-adj(f)@f),f),axis=1)
    def iso(r,s,seed):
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
    A=iso(2,3,31)
    B=iso(3,2,61)
    eta,om=np.array([.998,.002]),np.array([.998,.001,.001])
    R=np.kron(W,W)
    E=0.
    D=0.
    b=np.kron(a,a)
    for h,r,s0 in product(range(2),range(2),range(3)):
        X=A[:,h,s0,:,r]*sqrt(eta[r])
        Y=B[:,h,r,:,s0]*sqrt(om[s0])
        E+=norm2(np.einsum("ji,iku->jku",X,R)-np.einsum("ji,kiu->kju",Y,R))
        D+=np.trace(b@adj(X)@X).real+np.trace(b@adj(Y)@Y).real
        D-=2*(np.trace(b@X).conj()*np.trace(b@Y)).real
    assert 0<E<D
    print("qubit errors squared %.10f %.10f"%(E,D))


if __name__=="__main__":
    regular()
    P=exact()
    powers(P)
    wire(P)
