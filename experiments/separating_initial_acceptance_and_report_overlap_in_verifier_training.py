"""Two budgets and two reflections. The only check is the original signed print.

Dense NumPy arithmetic for tiny systems. The independent spectrum and all
intermediate reads auditing the coherent trajectory are diagnostic only.
"""
from math import pi, sqrt

import numpy as np

from using_a_fixed_verifier_mixer_after_erasing_the_report_work import (
    File, H, TARGET, TOL, axis, columns, close, phase
)
from paying_for_verifier_calls_to_learn_the_successful_report_directions import (
    Gates, GroupMixer, skew
)
from counting_early_verifier_queries_for_a_single_report_phase import random_cap


def limit(bound):
    k = 2
    while k*k*bound < 1-1e-12:
        k *= 2
    return k


def score(v):
    return np.linalg.norm(v)**2


class Axes:
    """Controlled axes on b,z. The second summand vanishes on every report."""
    def __init__(self,data,lam):
        self.n = len(data.words)//8
        self.d = len(lam)
        self.k = data.k
        alias = np.array([0,1,0,-1],complex)/sqrt(2)
        u = np.sqrt(lam[:,None])/2+np.sqrt(1-lam[:,None])*alias
        self.unitary = columns(u)

    def gates(self,v,reverse):
        p = axis(v,0,TARGET.conj().T if reverse else TARGET)
        for i in range(3,self.k+3):
            p = axis(p,i,H)
        m = self.unitary if reverse else self.unitary.conj().transpose(0,2,1)
        return np.einsum("dij,tjbd->tibd",m,p.reshape(-1,4,2,self.d)).reshape(v.shape)

    def forward(self,v):
        return self.gates(v,False)

    def inverse(self,v):
        return self.gates(v,True)


def initial(data,mix,f,J,dead=False):
    """Generate Ω by checking all trial lengths *including failure*.
    Keep the weight of each hit. Every hit must have the same normalized
    state up to phase. No reflection about Ω.
    """
    psi = Gates(data,mix,f).start()
    y = mix.forward(psi)
    mask = data.good.copy()
    if dead:
        mask &= ((data.words&1)!=data.sign)
    y[~mask] = 0
    p = score(y)
    if p>1-TOL:
        p = 1.
    if dead:
        close(p,0.)
    verified = y/sqrt(p) if p else y
    a = mix.inverse(verified)
    q = score(psi.T@a.conj())
    x = psi
    prices = []
    theta = np.arcsin(sqrt(p))
    for j in range(J):
        out = mix.forward(x)
        hit = out*mask[:,None]
        prices.append(score(hit))
        close(hit,verified*np.sin((2*j+1)*theta))
        close(mix.inverse(hit),a*np.sin((2*j+1)*theta))
        if j+1<J:
            # Continue by an unmeasured reflection. The direct flag in
            # this loop is a separate diagnostic at the possible stop.
            b = mix.inverse(out-2*hit)
            x = 2*psi*np.vdot(psi,b)-b
    rate = (prices[0]+np.mean(prices))/2
    close(rate,random_cap(p,J))
    return p,q,rate,a,verified


def product(data,mix,a,accepted,u,L):
    """u includes scratch. Do not discard it or project it clean."""
    n,d = a.shape
    legs = u.shape[0]
    close(score(u),1.)
    close(score(a),1.)
    def test(v):
        # One call tensored with the identity on any scratch label.
        return np.stack([mix.forward(y) for y in v])

    def reset(v):
        return np.stack([mix.inverse(y) for y in v])

    def trial(g):
        return u[:,:,None]*g[None,None,:]

    def passes(v):
        return sum(data.verify(x).sum() for x in v)

    def coordinate(v):
        return np.einsum("ij,ijk->k",u.conj(),v)

    start = np.zeros((legs,n,d),complex)
    start[0] = a
    state = start
    # Independent verifier matrix. It uses all passing work and scratch
    # values. Its compressed spectral prediction knows no schedule.
    image = np.stack([test(trial(e))[:,data.good,:].flatten()
                      for e in np.eye(d)],axis=1)
    left,s,_ = np.linalg.svd(image,full_matrices=False)
    assert max(s)<=1+TOL
    lam = np.minimum(s,1.)**2
    lam[1-lam<TOL]=1.
    lam[lam<TOL]=0.
    hits = np.zeros_like(start)
    hits[0] = accepted
    weights = abs(left.conj().T@hits[:,data.good,:].flatten())**2
    assert weights.sum()<=1+TOL
    q = weights@lam
    close(q,score(coordinate(start)))
    costs,attempts = [],[]
    for j in range(L):
        # Measurement of the product projection unprepares the word and
        # scratch. Reprepare on fresh names with this subnormalized work.
        work = coordinate(state)
        again = trial(work)
        final = test(again)
        verified = passes(final)
        expect = weights*np.sin((2*j+1)*np.arcsin(np.sqrt(lam)))**2
        close(verified,expect@lam)
        close(score(work),expect.sum())
        costs.append(verified)
        attempts.append(score(work))
        if j+1<L:
            v = state-2*again
            y = test(v)
            y[:,~data.good,:] *= -1
            state = reset(y)
            close(score(state),1.)
    result = (costs[0]+np.mean(costs))/2
    prob = (attempts[0]+np.mean(attempts))/2
    direct = sum(w*t*random_cap(float(t),L) for w,t in zip(weights,lam))
    close(result,direct)
    assert q<=8*result+1/L**2+TOL
    assert result<=prob+TOL
    return q,result,prob,costs[0],costs[1]

def angles(side):
    data=File(1,side)
    lam = np.array([.25,1/64,0])
    eta = np.array([1/32,15/32,1/2])
    mix=Axes(data,lam)
    u=data.target[None,:]/sqrt(len(data.words))
    f=data.target[:,None]*np.sqrt(eta)
    p0=eta@lam
    b0=eta@(lam**2)/p0
    J,L=limit(p0),limit(b0/8)
    p,b,rate,a,y=initial(data,mix,f,J)
    close(np.array([p,b]),np.array([p0,b0]))
    close(data.verify(y),eta*lam/p)
    close(np.array(initial(data,mix,f,J,True)[:3]),0)
    q,res,prob,short,next_step=product(data,mix,a,y,u,L)
    close(q,b0)
    close(eta@(lam**3)/p0,short)
    close(product(data,mix,a,y,u,8)[1],.052716098051523524)
    public=data.verify(mix.forward(u.T*np.eye(3)[0])).sum()
    close(public,max(lam))
    print("angles",side,"P,b",p,b,"direct,one",short,next_step,
          "flags",rate,prob,"verified",rate*res,"cap",2*(J+L-1))
    # Include the unit and zero overlap endpoints. The pure identity case
    # and an extra sign with zero report average hit opposite endpoints.
    for val in [1.,1/16,1/1024]:
        axy=Axes(data,np.array([val]))
        ones=data.target[:,None]
        p,b,rate,a,y=initial(data,axy,ones,limit(val))
        close(np.array([p,b]),np.array([val,val]))
        q,res,prob,short,_=product(data,axy,a,y,u,limit(val/8))
        close(short,val**2)
        close(res,val*prob)
        assert res>=val/8-TOL
        if val<1:
            null=u*(1.-2*data.labels)
            close(np.array(product(data,axy,a,y,null,4)),0.)


def grouped(side,k=3):
    data=File(k,side)
    d=1<<k
    f=data.target[:,None]*np.eye(d)[data.labels]
    rng=np.random.default_rng(4001+side)
    raw=rng.normal(size=d)+1j*rng.normal(size=d)
    u=data.target*phase(raw)[data.labels]/sqrt(len(f))
    for h in range(k+1):
        r=1<<h
        J,L=limit(r/d),limit(1/(8*d))
        joint=limit(r/(2*d*d))
        scores=[]
        for group in range(d//r):
            mix=GroupMixer(k,h,group)
            p,b,rate,a,y=initial(data,mix,f,J)
            close(np.array([p,b]),np.array([r/d,1/d]))
            q,res,_,short,_=product(data,mix,a,y,u[None,:],L)
            close(np.array([q,short]),np.array([b,b*b]))
            close(res,b*random_cap(b,L))
            scores.append(res*rate)
            close(np.array(initial(data,mix,f,J,True)[:3]),0.)
        close(np.array(scores),scores[0])
        print("partition",side,r,"rate",scores[0],"early",
              2*(J+L-1),"previous cap",4*joint-2)


def features(values):
    safe=values/np.maximum(1.,np.linalg.norm(values,axis=1))[:,None]
    return np.column_stack([safe,np.sqrt(np.maximum(0.,1-np.linalg.norm(safe,axis=1)**2))])


def overlap_table(data,f,rng,count,penalty,shots):
    """For a small test use a noisy compressed Gram and two explicit
    histories of empirical overlap estimates, held fixed per report."""
    keys=np.column_stack([data.labels,data.target])
    _,ix,rev=np.unique(keys,return_index=True,return_inverse=True,axis=0)
    close(f[ix][rev],f)
    sample=f[rng.integers(len(f),size=count)].T
    def noisy(x):
        def quad(z):
            raw=rng.binomial(shots,np.clip((z+1)/2,0,1))
            return raw*(2./shots)-1.
        return quad(x.real)+1j*quad(x.imag)
    gram=sample.conj().T@sample
    obs=noisy(gram)
    estimate=(obs+obs.conj().T)/(2*count)
    assert np.linalg.norm(estimate-gram/count,2)<penalty
    W=np.linalg.inv(np.linalg.cholesky(estimate+2*penalty*np.eye(count)))
    fit=W@sample.conj().T/sqrt(count)
    assert np.linalg.norm(fit,2)<=1+TOL
    ideal=features((fit@f.T).T)
    local=sample.conj().T@f[ix].T
    table=[features((W@noisy(local)/sqrt(count)).T)[rev] for _ in range(2)]
    return ideal,table


def scratch_case(side):
    data,mix,f,h,_=skew(side)
    n=len(f)
    J,L=8,16
    p,b,rate,a,y=initial(data,mix,f,J)
    close(np.array([p,b]),np.array([1/64,1/32]))
    close(np.array(initial(data,mix,f,J,True)[:3]),0.)
    # The precise first coordinate without the padding cancels.
    unpadded=phase(f@h.conj())/sqrt(n)
    close(np.array(product(data,mix,a,y,unpadded[None,:],L)),0.)
    rng=np.random.default_rng(7070+side)
    ideal,noisy=overlap_table(data,f,rng,64,1/32,1<<15)
    obj=score(ideal.T@a.conj()/sqrt(n))
    # Evaluate inner products with 4096 Gaussian directions at once.
    d=ideal.shape[1]
    z=rng.normal(size=(d,4096))+1j*rng.normal(size=(d,4096))
    vec=phase(ideal@z)/sqrt(n)
    rounded=score(vec.T@a.conj())/z.shape[1]
    assert rounded>pi*obj/4-.002
    stats=[]
    for i in range(12):
        exact=vec[:,i][None,:]
        q,res,_,_,_=product(data,mix,a,y,exact,L)
        # Hadamard on a clean bit, two controlled phases, Hadamard again.
        # Both histories only use a value recovered from the signed report.
        u=H@np.stack([phase(t@z[:,i])/sqrt(n) for t in noisy])/sqrt(2)
        assert score(u[1])>1e-10
        q1,res1,prob,_,_=product(data,mix,a,y,u,L)
        stats.append([q,rate*res,q1,rate*res1,rate*prob,score(u[1])])
    print("padded",side,"objective",obj,"Gaussian",rounded,
          "clean,dirty pairs,second flag,residual",
          np.round(np.mean(stats,axis=0),8))


def fresh():
    data=File(3,0)
    d=8
    for a in range(4):
        r=1<<a
        mix=GroupMixer(3,a,d//r-1)
        group=data.labels%r
        phases=np.exp(2j*pi*np.outer(group,np.arange(r))/r)
        z=data.target[:,None]*phases/sqrt(len(group))
        image=mix.forward(data.target[:,None]*np.eye(d)[data.labels]/sqrt(len(group)))
        image[~data.good]=0
        omega=mix.inverse(image)/sqrt(score(image))
        hit=[]
        for i in range(r):
            work=z[:,i].conj()@omega
            close(score(work),1/d)
            work/=sqrt(score(work))
            row=[mix.check(data,state[:,None]*work) for state in z.T]
            hit.append(row)
        close(np.array(hit),np.eye(r)/d)
        close(np.mean(hit),1/(d*r))
        print("reuse",r,"same",1/d,"resampled",np.mean(hit))

if __name__=="__main__":
    for sign in [0,1]:
        angles(sign)
        grouped(sign)
        scratch_case(sign)
    fresh()
