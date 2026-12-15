"""A small transition between two broad work marginals.

Only verification audits use the pulled-back state. The conversion sees
the signed input, the initial operation, its inverse and the numerical
promise. All words are included, including unused output work labels.
"""
from math import comb, pi, sqrt

import numpy as np

from using_a_fixed_verifier_mixer_after_erasing_the_report_work import (
    File, Mixer, X, H, axis, phase, close, TOL, columns
)
from keeping_the_verifier_mixer_when_the_work_has_small_effective_rank import (
    two_coins, gram_fit, lcu
)


def pullback(data,mix,first):
    """Prepare and verify, then audit with the normalized inverse image."""
    psi = first/sqrt(len(first))
    prob = mix.check(data,psi)
    v = mix.forward(psi)
    v[~data.good] = 0
    close(np.linalg.norm(v)**2,prob)
    omega = mix.inverse(v/sqrt(prob))
    close(np.vdot(omega,psi),sqrt(prob))
    C = psi.T@omega.conj()
    close(np.trace(C),sqrt(prob))
    rho = psi.T@psi.conj()
    sig = omega.T@omega.conj()
    return prob,C,rho,sig


def broad(k,sign,adverse):
    d = 1<<k
    # s changes the projection length. The other two signs are private
    # to either the prepared or the accepted state on each common label i.
    data = File(k+3,sign)
    basis = np.exp(2j*pi*np.outer(np.arange(4*d),np.arange(4*d))/(4*d))/sqrt(4*d)
    a = basis.T
    source,check = [],[]
    for x in range(8*d):
        s,t,u = [(-1)**((x>>bit)&1) for bit in range(3)]
        i = x>>3
        b = (1. if s==1 else .5) if adverse else 1/sqrt(2)
        source.append(b*a[0]+t*sqrt(1-b*b)*a[1+i])
        check.append(((s if adverse else 1)*a[0]+1j*u*a[d+1+i])/sqrt(2))
    f = data.target[:,None]*np.array(source)[data.labels]
    mix = Mixer(np.array(check))
    p,c,rho,sig = pullback(data,mix,f)
    close(p,1/32 if adverse else 1/4)
    close(c,sqrt(p)*np.outer(a[0],a[0].conj()))
    for state,large in ((sig,.5),(rho,.625 if adverse else .5)):
        close(np.linalg.eigvalsh(state)[::-1],
              [large]+[(1-large)/d]*d+[0]*(3*d-1))
    z = f@a[0].conj()
    plain = mix.check(data,phase(z)[:,None]*a[0]/sqrt(len(f)))
    close(plain,0 if adverse else .5)
    weighted = [mix.check(data,alpha[:,None]*a[0]/sqrt(len(f))) for alpha in two_coins(z)]
    assert np.mean(weighted)>=p/16-TOL
    print("project",sign,d,adverse,"rows",len(data.rows),"P",round(p,8),
          "plain",round(plain,8),"four phases",round(float(np.mean(weighted)),8))
    return data,mix,f,c,rho



class GroupMixer(Mixer):
    """The desired zero-work row has support on one label group."""
    def __init__(self,k,h,group,pad=0):
        super().__init__(np.tile(np.eye(1<<k,dtype=complex),(1<<pad,1)))
        self.active = k
        self.h = h
        self.group = group
        assert group < 1<<(k-h)

    def controls(self,p,inverse):
        a,q = p[:,:1],p[:,1:]
        for bit in range(1,3+self.h):
            a = axis(a,bit,H)
        for bit in range(3+self.h,3+self.active):
            if self.group>>(bit-3-self.h)&1:
                a = axis(a,bit,X)
        for bit in range(3+self.active,3+self.k):
            a = axis(a,bit,H)
        q = axis(q,1,X)
        q = axis(q,2,H@X if inverse else X@H)
        return np.concatenate([a,q],axis=1)


def groups(k,sign,pad=0):
    data = File(k+pad,sign)
    d = 1<<k
    n = len(data.words)
    f = data.target[:,None]*np.eye(d)[data.labels%d]
    rng = np.random.default_rng(1898+sign)
    for h in range(k+1):
        r = 1<<h
        p = r/d
        exposed,unknown,random = [],[],[]
        # This law and the second (equal-coordinate) one are both held
        # fixed for all choices of the subset, including each phase table.
        g = rng.normal(size=d)+1j*rng.normal(size=d)
        g /= np.linalg.norm(g)
        ph = np.exp(2j*pi*rng.random(n))
        mask = data.words[(data.words&2)!=0]
        ph[mask] = ph[mask&~4]
        fixed = data.target[:,None]*np.ones(d)/sqrt(d*n)
        for block in range(d//r):
            mix = GroupMixer(k,h,block,pad)
            good = np.arange(d)//r==block
            orig,c,rho,sig = pullback(data,mix,f)
            close(orig,p)
            close(rho,np.eye(d)/d)
            close(sig,np.diag(good)/r)
            close(c,np.diag(good)/sqrt(r*d))
            exposed.append(mix.check(data,data.target[:,None]*good/sqrt(n*r)))
            unknown.append(mix.check(data,fixed))
            random.append(mix.check(data,ph[:,None]*g/sqrt(n)))
            assert random[-1]<=np.linalg.norm(g[good])**2/d+TOL
        close(np.array(exposed),p/r)
        close(np.array(unknown),p*p/r)
        assert np.mean(random)<=np.mean(unknown)+TOL
        print("partition",sign,pad,d,r,"unconverted",p,"fixed",round(np.mean(unknown),7),
              "mixed",round(np.mean(random),9),"given",round(np.mean(exposed),7))


def count_law(mean,L):
    # All outcomes from L coherent signed Hadamard tests, grouped by count.
    p = np.clip((1+mean)/2,0,1)
    q = np.array([comb(L,i)*p**i*(1-p)**(L-i) for i in range(L+1)]).T
    close(q.sum(axis=-1),1)
    return q


def clean_phases(z,L,delta):
    # s=1.  A shared estimate of both quadratures gives norm and overlap.
    # The scratch-zero amplitude after uncomputation is the mean of the
    # chosen phase under the coherent histogram *for each input report*.
    a,b = [count_law(x,L) for x in (z.real,z.imag)]
    grid = 2*np.arange(L+1)/L-1
    y = grid[:,None]+1j*grid[None,:]
    t = np.minimum(1,abs(y))
    rule = t*y/np.sqrt(abs(y)**2+delta**2)
    phases = np.array(list(two_coins(rule)))
    close(abs(phases),1)
    close(phases.mean(axis=0),rule/4)
    return np.einsum("ni,lij,nj->ln",a,phases,b,optimize=True)


def fit(data,mix,f,c,rho):
    """Report-dependent phases, retraining each sign on public assignments."""
    rng = np.random.default_rng(193067+data.sign)
    n,L,delta = 64,64,.01
    samples = f[rng.integers(0,len(f),n)].T.copy()
    weight,noisy = gram_fit(samples,rng,1<<17,1,.33)
    assert weight.shape==(n,1)
    block = columns(samples.T)
    h = samples/sqrt(n)
    err = np.linalg.norm(h.conj().T@h-noisy,2)
    dev = np.linalg.norm(h@h.conj().T-rho,2)
    assert np.linalg.eigvalsh(noisy)[-2]<.33
    flags,passed,ideal = [],[],[]
    for j in range(4):
        g,p = lcu(block,weight[:,0]*1j**j)
        flags.append(p)
        R = np.outer(g,g.conj())
        Q = np.eye(len(g))-R
        u = np.linalg.norm(Q@rho@Q,2)
        assert u<=.33+err+dev+TOL
        assert abs(np.trace(Q@c))<=sqrt(u)+TOL
        z = f@g.conj()
        radial = abs(z)*z/np.sqrt(abs(z)**2+delta**2)
        for alpha in two_coins(radial):
            ideal.append(mix.check(data,alpha[:,None]*g/sqrt(len(f))))
        clean = clean_phases(z,L,delta)
        # Equal work on the indistinguishable b=1, opposite-z pairs.
        mask = data.words[(data.words&2)!=0]
        close(clean[:,mask],clean[:,mask^4])
        for amp in clean:
            passed.append(p*mix.check(data,amp[:,None]*g/sqrt(len(f))))
    print("coherent",data.sign,"seed",round(min(flags),9),"dev",round(dev,9),
          "ideal",round(float(np.mean(ideal)),11),
          "times clean flags",round(float(np.mean(passed)),11))
    assert min(flags)>.35 and np.mean(passed)>.0002


def check():
    for side in (0,1):
        for test in (False,True):
            data,mix,f,c,rho = broad(2,side,test)
            if test:
                fit(data,mix,f,c,rho)
                nonnormal(data,f)
        groups(3,side)
        groups(3,side,2)
    # At large d the exact population threshold leaves only one axis.
    for exponent in (12,20,60):
        d = 1<<exponent
        assert 3/(8*d)<2*(1/32)/64
        assert 5/8+64*3/(8*d)<1-(1/32)/16
        print("omitted per initial direction",d,3/(8*d))



def nonnormal(data,f):
    """No simultaneous eigenbasis, several nonzero errors after truncation."""
    rng = np.random.default_rng(201+data.sign)
    d = f.shape[1]
    raw = rng.normal(size=(1<<data.k,d))+1j*rng.normal(size=(1<<data.k,d))
    raw /= np.linalg.norm(raw,axis=1)[:,None]
    mix = Mixer(raw)
    prob,c,rho,_ = pullback(data,mix,f)
    assert prob>0 and np.linalg.norm(c@c.conj().T-c.conj().T@c)>.0001
    assert np.linalg.norm(rho@c-c@rho)>.001
    u,s,vh = np.linalg.svd(c)
    m = 0
    for trial in range(4):
        if trial:
            vec = np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
        else:
            vec = np.linalg.eigh(rho)[1]
        for retained in range(d+1):
            q = vec[:,retained:]@vec[:,retained:].conj().T
            error = np.linalg.norm(q@rho@q,2)
            for rank in range(1,d+1):
                tail = s[rank:].sum()
                trunc = (u[:,:rank]*s[None,:rank])@vh[:rank,:]
                close(trunc,c@vh[:rank,:].conj().T@vh[:rank,:])
                assert np.linalg.norm(q@trunc)**2<=error+TOL
                assert abs(np.trace(q@c))<=tail+sqrt(rank*error)+TOL
                m += 1
    print("noncommuting",data.sign,m,"tests",round(prob,8))


if __name__=="__main__":
    check()
