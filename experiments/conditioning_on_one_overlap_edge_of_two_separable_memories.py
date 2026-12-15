"""First failed binary tests on a nonuniform chain with no doubly visible edge."""
from itertools import product
import numpy as np
from a_qubit_across_nonorthogonal_product_memories import stack, local, power


a,b,c,d=np.eye(4)
left=np.array([a,(a+b)/np.sqrt(2),c,(c+d)/np.sqrt(2)])
right=np.array([a,b,(b+c)/np.sqrt(2),d])
prob=np.array([1.,2.,3.,4.])/10
edges=[(0,1),(1,2),(2,3)]
I=np.eye(4)
u=np.sqrt(prob)
C=np.outer(u,u)


def gram(kets):
    marginal=(kets.T*prob)@kets
    K=kets@power(marginal,-.5)@kets.T
    T=K**2*np.outer(u,u)
    assert np.allclose(T@u,u)
    assert sum(abs(v-1)<1.e-10 for v in np.linalg.eigvalsh(T))>=2
    return T


def trace_charge(values,e,t,n):
    # Directly choose each active set, each residual letter, then each sign word.
    x,y=e
    residual=prob-t*(I[x]+I[y])/2
    assert min(residual)>=0
    result=0.
    for choices in product(range(5),repeat=n):
        keep=[i for i in range(n) if choices[i]==4]
        w=np.prod([t if k==4 else residual[k] for k in choices])
        if not keep: continue
        coeff=np.zeros(len(keep),complex)
        for signs in product((1,-1),repeat=len(keep)):
            inp=list(choices)
            for j,s in zip(keep,signs):
                inp[j]=x if s==1 else y
            coeff+=np.array(signs)*values[tuple(inp)]/2**len(keep)
        result+=w*np.vdot(coeff,coeff).real
    return result


def test(n,k):
    H=[np.outer((I[x]-I[y])/u,(I[x]-I[y])/u)/4 for x,y in edges]
    gap=np.linalg.eigvalsh(sum(H))[1]
    t=.125/k
    rng=np.random.default_rng(177+n+k)
    v=rng.normal(size=[4]*n)+1j*rng.normal(size=[4]*n)
    z=v.ravel()*stack([u]*n).ravel()
    budget=0.
    obs=np.zeros((len(z),len(z)))
    for e,L in zip(edges,H):
        K=I-t*L
        assert min(np.linalg.eigvalsh(K))>=1-1/(2*k)-1.e-12
        factor=t*sum(stack(L if i==j else K for j in range(n)) for i in range(n))
        cost=trace_charge(v,e,t,n)
        assert abs(cost-np.vdot(z,factor@z).real)<1.e-10
        budget+=cost
        obs+=factor
    proj=sum(stack(I-C if a else C for a in mask)
             for mask in product((0,1),repeat=n) if 1<=sum(mask)<=k)
    assert np.linalg.eigvalsh(obs-t*gap*proj/2)[0]>-1.e-10
    print("copies degree gap singleton energy",n,k,gap,budget)


if __name__=="__main__":
    p,q=gram(left),gram(right)
    singular=np.linalg.svd(power(p,.5)@power(q,.5),compute_uv=False)
    print("overlap Gram",singular)
    assert singular[1]<1-1.e-6
    for n in (1,2,3):
        for k in range(1,n+1):
            test(n,k)
