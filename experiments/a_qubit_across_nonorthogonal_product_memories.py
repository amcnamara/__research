"""Two placements of a fixed-dimensional quantum register. No label is read."""
from math import sqrt
import numpy as np
from where_the_first_purified_memory_copy_changes import power, stack, local, collective, alpha

p=(1+1/sqrt(2))/2
q=1-p
r=2*sqrt(p*q)
lower=np.array([[0.,p],[-q,0.]])/(p-q)
t0=p*lower[1,0]**2+q*lower[0,1]**2
oblique=np.array([[0.,sqrt(p/q)],[sqrt(q/p),0.]])
eps=1.e-9


def square(x):
    return np.vdot(x,x).real


def example(n):
    d=1<<n
    G=sum(local(n,oblique,i) for i in range(n))/n
    B=power(np.eye(d)-alpha*G.T@G,.5)
    iso=np.stack([B,sqrt(alpha)*G],axis=1)
    states=stack([np.array([[sqrt(p),sqrt(p)],[sqrt(q),-sqrt(q)]])]*n)
    y=(states*(B@states)).sum(0)
    return iso,2*(1-alpha/n-(y*y).mean()),2*(1-y.mean()**2)


def programs(n,kind):
    d=1<<n
    seed=np.random.default_rng(n+47)
    def draw(D):
        return seed.normal(size=(D,D))+1j*seed.normal(size=(D,D))
    if kind=="skew":
        h=min(.0005,.02/n)
        u=np.array([1-h,h])
        v=np.array([1-h,h*.8,h*.2])
    else:
        u=v=np.array([.6,.4])
    def make(x,y):
        a=len(x)
        b=len(y)
        m=1 if kind=="local" else 2
        if m==1:
            return np.linalg.qr(draw(d*a))[0].reshape(d,m,b,d,a)
        marker=example(n)[0]
        V=np.einsum("ahj,sr->ahsjr",marker,np.eye(b,a)).reshape(d*m*b,-1)
        if a>b:
            # Complete the isometry in the unused orthogonal output directions.
            valid=[j for j in range(a*d) if j%a<b]
            U=np.linalg.qr(V[:,valid],mode="complete")[0]
            V[:,[j for j in range(a*d) if j%a>=b]]=U[:,len(valid):d*a]
        if kind=="skew":
            W=draw(d*a)
            s,Q=np.linalg.eigh(W+W.conj().T)
            V=V@((Q*np.exp(1j*.001*s))@Q.conj().T)
        assert np.linalg.norm(V.conj().T@V-np.eye(a*d))<eps
        return V.reshape(d,m,b,d,a)
    return (make(u,v),u),(make(v,u),v)


def evaluate(V,eta,n):
    d=2**n
    ix=np.arange(d)
    signs=(-1.)**np.array([int(j).bit_count() for j in ix])
    H=signs[ix[:,None]&ix]
    prob=np.array([p**(n-int(j).bit_count())*q**int(j).bit_count() for j in ix])
    data=np.sqrt(prob[:,None])*H
    T=np.einsum("ax,ahsjr,jx->xhsr",data,V,data,optimize=True)
    coefficients=np.einsum("zx,xhsr->zhsr",H,T)/d
    f=coefficients*np.sqrt(eta)
    actual=V*np.sqrt(prob[None,None,None,:,None]*eta)
    def target(arr):
        split=arr[ix[:,None]^ix]
        return split.transpose(0,2,3,1,4)*np.sqrt(prob[:,None,None,None,None])
    if n<=4:
        # Restrict a uniform subset of coordinates and average over every
        # fixing. Its singleton mass includes every original nonconstant term.
        keep=.25
        total=0.
        sample=T*np.sqrt(eta)
        for mask in range(d):
            w=mask.bit_count()
            for j in range(n):
                if not (mask>>j)&1:
                    continue
                for fixed in range(d):
                    if mask&fixed:
                        continue
                    subs=[i for i in range(d) if i&~mask==fixed]
                    one=np.tensordot(H[1<<j,subs],sample[subs],axes=(0,0))/len(subs)
                    total+=keep**w*((1-keep)/2)**(n-w)*square(one)
        expected=sum(keep*i.bit_count()*(1-keep)**(i.bit_count()-1)*square(f[i])
                     for i in range(1,d))
        assert abs(total-expected)<1.e-11
    return T,coefficients,f,actual,target,prob


def witness(inputs,opp,n,eta,omega,cost):
    T,C,f,actual,target,prob=inputs
    d,m,s,h=f.shape
    assert square(target(f)-actual)<=cost+eps
    g=opp[2].transpose(0,1,3,2)
    assert square(target(g)-actual)<=cost+eps
    labels=np.array([1<<j for j in range(n)])
    degree=np.array([int(i).bit_count() for i in range(d)])
    # Include the actual reference and unreturned Schmidt halves.
    lowerings=[local(n,lower,n-1-i) for i in range(n)]
    biggest=0.
    for k in range(1,n+1):
        short=f.copy()
        short[degree>k]=0
        drop=square(f-short)
        assert drop<=r**(k/2)+4*m*r**k+4*cost+eps
        theta=target(short)
        delta=np.linalg.norm((actual-theta).ravel())
        for channel in range(m):
            R=C[labels,channel].conj()
            K=R.reshape(-1,h)
            K=K.conj().T@K
            assert np.linalg.norm(K,2)<=1+eps
            assert np.linalg.norm(sum(x@x.conj().T for x in R),2)<=1+eps
            test=sum(np.kron(L,J) for L,J in zip(lowerings,R))
            raw=square(theta.reshape(-1,d*h)@test.T)
            real=square(actual.reshape(-1,d*h)@test.T)
            initial=np.dot(K.diagonal().real,eta)
            assert abs(real-t0*initial)<eps
            baseline=t0*square(theta.reshape(-1,h)@power(K,.5).T)
            hit=0.
            first=0.
            for a in range(d):
                on=[i for i,z in enumerate(labels) if not a&z]
                if not on:
                    continue
                z=sum(short[a^labels[i]]@R[i].T for i in on)
                hit+=square(z)
                if a==0:
                    first=square(z)
            assert abs(raw-baseline-hit)<eps
            bound=sum(np.sqrt(omega[j]*eta[l])*abs(C[i,channel,j,l])**2
                      for i in labels for j in range(s) for l in range(h))
            assert bound**2<=first+eps
            maximum=8*(k+2)*np.linalg.norm(lower,2)**2*delta+t0*(cost+2*delta)
            assert hit<=maximum+eps
            biggest=max(biggest,hit)
    return biggest


def compare(n,kind):
    (A,eta),(B,omega)=programs(n,kind)
    first=evaluate(A,eta,n)
    other=evaluate(B,omega,n)
    f=first[2]
    g=other[2].transpose(0,1,3,2)
    raw=2-2*np.vdot(f,g).real
    independent=2-2*np.vdot(f[0],g[0]).real
    assert raw+eps>=square(f-g)
    if kind=="local":
        assert raw>=(1-r)*independent-eps
    if kind=="flag":
        old=example(n)
        assert abs(raw-old[1])<eps and abs(independent-old[2])<eps
    levels = [2**i for i in range(n)]
    mixed = np.sqrt(eta)*np.sqrt(omega)[:,None]
    penalty = np.linalg.norm(first[1][levels]*np.sqrt(mixed))**2
    penalty += np.linalg.norm(other[1][levels]*np.sqrt(mixed.T))**2
    assert square(f[levels])+square(g[levels])<=raw+penalty+eps
    left=witness(first,other,n,eta,omega,raw)
    right=witness(other,first,n,omega,eta,raw)
    # Project only the no-hit and a single direction of the growing wire.
    if kind=="flag":
        print("compression",n,collective(n),alpha/n,alpha*(1-1/n))
    print(kind,n,"true,independent",raw,independent,"lowering",left,right)


if __name__=="__main__":
    for n in range(1,5):
        for kind in ("flag","skew","local"):
            compare(n,kind)
    for n in (5,6,8):
        V,x,y=example(n)
        print("compressed",n,x,y,"active",alpha/n)
