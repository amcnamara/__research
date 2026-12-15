"""Exact cut test on split quantum records. Physical words have leading bit one."""
from math import log2, sqrt
import numpy as np
from numpy.linalg import norm, eigvalsh
from a_late_cubic_parity_and_an_early_correlated_filter import cubes
from sidon_interfaces import multiply


def parity(x):
    return (-1)**int(x).bit_count()


def table(bits,j,mask):
    q=1<<bits
    if bits==11:
        modulus=q+5
        a=1
        points=set()
        for _ in range(q-1):
            points.add(a)
            a=multiply(a,2,bits,modulus)
        assert a==1 and len(points)==q-1
        labels=[multiply(x,multiply(x,x,bits,modulus),bits,modulus)
                for x in range(q//2,q)]
    else:
        labels=cubes(bits)[q//2:]
    return np.array([parity(c&mask) for c in labels]).reshape((-1,1<<j)).T


def bilinear(S):
    # Factor the cross term directly from the printed sign array.
    l=S[:,0]
    h=S[0]*S[0,0]
    X=np.zeros(len(l),int)
    Y=np.zeros(len(h),int)
    W=S*l[:,None]*h[None,:]
    r=0
    while (W<0).any():
        i,j=np.argwhere(W<0)[0]
        u=W[:,j]<0
        v=W[i]<0
        X+=u<<r
        Y+=v<<r
        W[u[:,None]&v[None,:]]*=-1
        r+=1
    for side in (X,Y):
        assert np.all(np.bincount(side,minlength=1<<r)==len(side)//(1<<r))
    assert np.array_equal(S,l[:,None]*h*np.vectorize(parity)(X[:,None]&Y))
    return r,X,Y


def H(p):
    return -sum(x*log2(x) for x in p if x>1.e-12)


def ent(mat):
    if len(mat)>mat.shape[1]:
        mat=mat.T
    return H(eigvalsh(mat@mat.T))


def controls(n):
    # Binary companion of X^n+X+1. Only invertibility of L and I+L is needed.
    k=1<<n
    L=np.array([((2*a)%k)^(3*(a>>(n-1))) for a in range(k)])
    inv=np.argsort(L)
    assert set(L)==set(L^np.arange(k))==set(range(k))
    return k,L,inv


def test_labels(n):
    k,L,inv=controls(n)
    a,b=np.indices((k,k))
    count=0
    for x in range(k*k):
        alpha,beta=x%k,x//k
        for y in range(k*k):
            gamma,delta=y%k,y//k
            # Swapped physical labels and untouched reference labels.
            left,ra=b^gamma,a^b
            right,rb=a^beta,a^L[b]
            # Alice reads x, Bob reads y.
            a1=right^gamma
            b1=left^inv[beta]
            assert np.all((ra^beta^inv[beta])==(a1^b1))
            assert np.all((rb^gamma^L[gamma])==(a1^L[b1]))
            exponent=(a&alpha)^(L[b]&delta)^((left^ra)&alpha)^((right^rb)&delta)
            assert np.all(np.vectorize(parity)(exponent)==parity(x&y))
            count+=k*k
    return count


def reference(S,n=2):
    # Within each local side, compress duplicated classical flags to one
    # label and each pair (tag, purifier) to its two orthogonal Bell vectors.
    k,L,inv=controls(n)
    r,x,y=bilinear(S)
    s=min(r,2*n)
    l,h=S.shape
    M=np.zeros((l,2,2,k,k,h,2,k,k))
    a,b=np.indices((k,k))
    a,b=a.ravel(),b.ravel()
    ra=a^b
    rb=a^L[b]
    assert len(set(zip(ra,rb)))==k*k
    for u,X in enumerate(x):
        alpha,beta=X%k,X//k%k
        for v,Y in enumerate(y):
            c,d=Y%k,Y//k%k
            amp=np.array([parity(alpha&i)*parity(d&L[j]) for i,j in zip(a,b)])
            for p in range(2):
                M[u,p,0,a^beta,ra,v,0,b^c,rb]=amp
                M[u,p,1,b^c,ra,v,1,a^beta,rb]=(-1)**p*S[u,v]*amp
    M/=2*k*sqrt(l*h)
    # Erase orientation flags coherently, restoring the genuine two
    # Werner sectors with weights proportional to the dimensions.
    W=M.sum(axis=(2,6))
    assert abs(norm(W)-1)<1.e-11
    for p in range(2):
        densities=(W[:,p]**2).sum(axis=(1,2,4,5))
        assert norm(densities-(1+(-1)**p*S/k)/(2*l*h))<1.e-11
    def check(mat):
        D=mat.reshape(l*2*k*k,-1)
        return ent(D)
    w0=check(W)
    w1=check(W*S[:,None,None,None,:,None,None])
    assert w1-w0>=s-1-1.e-9
    assert abs(norm(M)-1)<1.e-11
    H0=ent(M.reshape(l*4*k*k,-1))
    # Apply the external answer phase. This is the true final vector of
    # every clean return; no postselection or entropy truncation is used.
    M*=S[:,None,None,None,None,:,None,None,None]
    H1=ent(M.reshape(l*4*k*k,-1))
    assert abs(H0-(1+2*n+(r-s)/2))<1.e-10
    assert abs(H1-(1+2*n+(r+s)/2))<1.e-10
    assert abs(H1-H0-s)<1.e-10
    return r,s,H0,H1,w0,w1


def returns():
    print("exact relabelings",sum(test_labels(n) for n in (2,3)))
    for bits in (3,5,7,9,11):
        for mask in range(1,64):
            S=table(bits,bits//2,mask)
            if bilinear(S)[0]==bits//2:
                print("bits mask r s before after tilted_before tilted_after",bits,mask,*reference(S))
                break
        else:
            raise ValueError("missing rank")


def swap(k):
    return np.eye(k*k).reshape(k,k,k,k).swapaxes(0,1).reshape(k*k,k*k)


def blocks(k,kind):
    # Both physical memory registers list tag first and bulk second.
    if kind=="werner":
        d=k
        J=swap(d)
        read=J
        tag=np.diag([(-1)**i for i in range(d)])
    else:
        d=2*k
        J=np.zeros((d*d,d*d))
        tag=np.diag(np.repeat([1.,-1.],k))
        for i in range(d):
            for j in range(d):
                a,b=(i,j) if kind=="easy" else ((i//k)*k+j%k,(j//k)*k+i%k)
                J[i*d+j,a*d+b]=tag[i,i]*tag[j,j]
        read=np.kron(tag,tag) if kind=="easy" else np.kron(np.diag([1.,-1.]),swap(k))
    assert norm(J@J-np.eye(d*d))==0
    tags=np.kron(tag,tag)
    I=np.eye(d*d)
    densities={}
    for sign in (-1,1):
        P=(I+sign*J)/2
        rho=P/np.trace(P)
        densities[sign]=rho
        eye=np.eye(d)/d
        for i in (0,1):
            assert norm(np.trace(rho.reshape(d,d,d,d),axis1=i,axis2=i+2)-eye)<1.e-12
        if kind=="hard":
            # After the right bulk moves, Alice holds the first tag
            # and both payloads. Bob measures just his remaining tag.
            Q=np.kron(read,np.diag([1.,-1.])).reshape(2,k,k,2,2,k,k,2)
            q=Q.transpose(0,1,3,2,4,5,7,6).reshape(d*d,d*d)
        else:
            q=read
        assert norm(q@rho-sign*rho)<1.e-12
        if kind!="werner":
            assert abs(np.trace(tags@rho)-sign*(1 if kind=="easy" else 1/k))<1.e-12
    assert norm(densities[1]@densities[-1])<1.e-12
    return densities


def physical(S,k,kind):
    D=blocks(k,kind)
    d=k if kind=="werner" else 2*k
    l,h=S.shape
    rank,x,y=bilinear(S)
    # Classical key copies and memory purification form the last register.
    psi=np.zeros((l,2,d,h,d,2*l*h*d*d))
    for u in range(l):
        for v in range(h):
            for p in range(2):
                place=((2*u+p)*h+v)*d*d
                R=D[(-1)**p*S[u,v]]
                square_root=R*sqrt(np.linalg.matrix_rank(R))
                assert norm(square_root@square_root-R)<1.e-11
                psi[u,p,:,v,:,place:place+d*d]=square_root.reshape(d,d,-1)/sqrt(2*l*h)
    assert abs(norm(psi)-1)<1.e-10

    # Compute on pure A,M,B,R. H(AR)=H(MB) and H(ABR)=H(M).
    def cost(phi):
        def val(ax):
            rest=tuple(i for i in range(4) if i not in ax)
            return ent(phi.transpose(ax+rest).reshape(np.prod([phi.shape[i] for i in ax]),-1))
        return (val((0,1))+val((1,2))-val((0,))-val((2,)))/2

    # Send right memory (or just its bulk), preserving both ends.
    chi=psi.reshape(2*l*d,h*d//k,k,-1).swapaxes(1,2)
    sent=cost(chi)
    # Instead send only the linear action x. Use local signs in the two answers.
    feed=np.zeros((l,2,d,1<<rank,h,d,psi.shape[-1]))
    for u in range(l):
        feed[u,:,:,x[u],:,:,:]=psi[u]
    compact=cost(feed.reshape(2*l*d,1<<rank,h*d,-1))
    assert abs(compact-rank/2)<1.e-10
    expect=log2(k)
    if kind=="werner":
        expect=.25*log2((k*k+k)*(k*k-k)/4)
        expect+=sum(H([(row>0).mean(),(row<0).mean()]) for row in S)/(2*l)
    assert abs(expect-sent)<1.e-10
    return compact,sent


def werner_blocks(d):
    # Average the four-term projectors of every crossed unordered pair.
    from itertools import combinations
    I=np.eye(d*d)
    sectors=blocks(d,"werner")
    gamma=(d-1)/(d+1)
    for sign in (-1,1):
        mix=np.zeros_like(I)
        for L in combinations(range(d),d//2):
            for i in L:
                for j in set(range(d))-set(L):
                    a,b=i*d+j,j*d+i
                    mix[a,a]+=1
                    mix[b,b]+=1
                    mix[a,b]+=sign
                    mix[b,a]+=sign
        mix/=np.trace(mix)
        assert eigvalsh(sectors[sign]-gamma*mix).min()>-1.e-12
        assert eigvalsh(sectors[sign]-d/(d+1)*(1+sign/d)*sectors[sign]).min()>-1.e-12
    print("Werner weights",d,gamma,d/(d+1))


def original_coupling(n):
    # Undo the Bell-label compression and check the physical density
    # at every possible pair of Pauli choices. References remain external.
    k,L,inv=controls(n)
    d=2*k
    target=blocks(k,"hard")
    a,b=np.indices((k,k))
    a,b=a.ravel(),b.ravel()
    rc=(a^b)*k+(a^L[b])
    for x in range(k*k):
        for y in range(k*k):
            alpha,beta=x%k,x//k
            c,delta=y%k,y//k
            amp=np.array([parity(alpha&i)*parity(delta&L[j]) for i,j in zip(a,b)])
            i,j=a^beta,b^c
            for sign in (-1,1):
                V=np.zeros((d*d,d*d))
                for tagA in (0,1):
                    for tagB in (0,1):
                        loc=rc+(2*tagA+tagB)*k*k
                        first=tagA*k*d+tagB*k
                        V[first+i*d+j,loc]+=amp
                        V[first+j*d+i,loc]+=sign*amp*(-1)**(tagA+tagB)
                V/=sqrt(2)*d
                assert norm(V@V.T-target[sign])<1.e-11
    print("uncompressed densities",2*k**4)


def silent():
    # At the rank-one mask use one EPR pair and ignore the hiding record.
    S=table(3,1,2)
    Z=np.diag([1.,-1.])
    X=np.array([[0.,1.],[1.,0.]])
    left=[Z,X]
    right=[(Z*S[0,j]+X*S[1,j])/sqrt(2) for j in range(2)]
    epr=np.eye(2).ravel()/sqrt(2)
    m=sum(S[i,j]*epr@np.kron(a,b)@epr for i,a in enumerate(left)
          for j,b in enumerate(right))/4
    assert abs(m-1/sqrt(2))<1.e-12
    print("rank one, blind entangled",m,"versus d=8 tag",1/4)


def experiments():
    original_coupling(2)
    silent()
    for k in (2,4):
        a,b=blocks(k,"easy"),blocks(k,"hard")
        assert norm(a[1]+a[-1]-b[1]-b[-1])==0
    for d in (4,8):
        werner_blocks(d)
    for mask in range(8):
        S=table(3,1,mask)
        A,B=physical(S,4,"hard")
        C,D=physical(S,4,"werner")
        print("GF8 mask, rank action and bulk, Werner action and full",mask,
              *(round(t,9) for t in (A,B,C,D)))


if __name__=="__main__":
    returns()
    experiments()
