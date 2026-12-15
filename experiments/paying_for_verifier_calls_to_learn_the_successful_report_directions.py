"""Fit the left side with the original preparation. Pay for the right
direction using the actual success flag and the inverse of the mixer.
"""
from math import sqrt

import numpy as np

from using_a_fixed_verifier_mixer_after_erasing_the_report_work import (
    File, Mixer, H, axis, phase, close, TOL, columns
)
from keeping_the_verifier_mixer_when_the_work_has_small_effective_rank import (
    two_coins, gram_fit, lcu
)
from preserving_a_verified_report_phase_through_a_low_rank_transition import (
    pullback, GroupMixer, clean_phases
)


class Gates:
    """Explicit columns for a diagnostic on the full signed input."""
    def __init__(self,data,mix,f):
        self.file = data
        self.m = mix
        self.blocks = columns(f)

    def G(self,state,rev=False):
        if rev:
            state = np.einsum("xij,xi->xj",self.blocks.conj(),state)
        for i in range(self.file.k+3):
            state = axis(state,i,H)
        if not rev:
            state = np.einsum("xij,xj->xi",self.blocks,state)
        return state

    def start(self):
        v = np.zeros((self.m.n*8,self.m.d),complex)
        v[0,0] = 1
        u = self.G(v)
        close(self.G(u,True),v)
        return u

    def prepare(self,dead=False):
        after = self.m.forward(self.start())
        accept = self.file.good.copy()
        if dead:
            accept &= (self.file.words&1)!=self.file.sign
        flagged = np.stack([after*accept[:,None],after*(~accept)[:,None]])
        back = np.array([self.m.inverse(x) for x in flagged])
        close(np.linalg.norm(back),1)
        # Reverse the flag preparation.
        uncomputed = np.stack([self.m.forward(x) for x in back])
        uncomputed[:,~accept] = uncomputed[::-1,~accept]
        close(uncomputed[1],0)
        close(uncomputed[0],after)
        close(self.m.inverse(uncomputed[0]),self.start())
        return back

    def block(self,h,dead=False):
        state = self.prepare(dead)
        # Work swap. The new input leg contains h. Undo G on word and work.
        triple = np.einsum("bxj,i->bxij",state,h)
        out = np.empty_like(triple)
        for b in (0,1):
            for j in range(len(h)):
                out[b,:,:,j] = self.G(triple[b,:,:,j],True)
                close(self.G(out[b,:,:,j]),triple[b,:,:,j])
        close(np.linalg.norm(out),1)
        return out[0,0,0]


def skew(side,k=2):
    data = File(k+3,side)
    d = 1<<k
    a = np.eye(4*d,dtype=complex)
    b = (a[0]+1j*a[-1])/sqrt(2)
    f,cols = [],[]
    for x in range(8*d):
        s,t,u = [(-1)**((x>>j)&1) for j in range(3)]
        ell = (3+s)/4
        f.append(ell*a[0]+t*sqrt(1-ell**2)*a[1+x//8])
        cols.append((s*b+u*a[1+d+x//8])/sqrt(2))
    return data,Mixer(np.array(cols)),data.target[:,None]*np.array(f)[data.labels],a[0],b


def price(q,T):
    p = 1-(1-q)**T
    assert q<=(q+1/T)*p+TOL
    return p


def first(side):
    data,mix,f,a,b = skew(side)
    gate = Gates(data,mix,f)
    P,c,rho,_ = pullback(data,mix,f)
    close(P,1/64)
    close(c,np.outer(a,b.conj())/sqrt(32))
    close(np.trace(c.conj().T@c),1/32)
    close(P*np.trace(c.conj().T@rho@c),5/16384)
    close(gate.start(),f/sqrt(len(f)))
    candidate = gate.block(a)
    close(candidate,sqrt(P)*c.conj().T@a)
    q = np.linalg.norm(candidate)**2
    close(q,1/2048)
    g = candidate/sqrt(q)
    close(g,b)
    close(gate.block(a,True),0)
    z = f@a.conj()
    close(mix.check(data,phase(z)[:,None]*g/sqrt(len(f))),0)
    stat = np.mean([mix.check(data,h[:,None]*g/sqrt(len(f))) for h in two_coins(z)])
    print("right direction",side,q,stat,stat*q,stat*price(q,2048))


def trained(side):
    data,mix,f,_,_ = skew(side)
    gate = Gates(data,mix,f)
    rng = np.random.default_rng(77812+side)
    samples = f[rng.integers(0,len(f),64)].T.copy()
    weight,noisy = gram_fit(samples,rng,1<<17,1,.33)
    assert np.count_nonzero(np.linalg.eigvalsh(noisy)>.33)==1
    p_seed,block = [],[]
    stat,paid,raw = [],[],[]
    for j in range(4):
        h,fitted = lcu(columns(samples.T),weight[:,0]*1j**j)
        # Keep even the one-try LCU cost when preparing the input to the SWAP.
        candidate = gate.block(h)
        blockprob = np.linalg.norm(candidate)**2
        q = fitted*blockprob
        g = candidate/sqrt(blockprob)
        p_seed.append(fitted)
        block.append(q)
        y = f@h.conj()
        # Four phases of a measured radial mean with s=1, returned clean.
        for alpha in clean_phases(y,64,.01):
            val = mix.check(data,alpha[:,None]*g/sqrt(len(f)))
            stat.append(val)
            paid.append(val*price(q,2048))
            raw.append(val*q)
    assert .0001<min(block)<.001
    assert np.mean(paid)>.0001
    print("trained",side,"left",min(p_seed),"joint flag",min(block),
          "conditional",np.mean(stat),"one",np.mean(raw),"2048",np.mean(paid))


def partition(side,k=3):
    data = File(k,side)
    d = 1<<k
    f = data.target[:,None]*np.eye(d)[data.labels]
    h = (1j)**np.arange(d)/sqrt(d)
    for a in range(k+1):
        r = 1<<a
        p = r/d
        # Keep the work direction h fixed. No choice uses the group label.
        count = 0
        for j in range(d//r):
            mix = GroupMixer(k,a,j)
            gate = Gates(data,mix,f)
            p0,c,_,_ = pullback(data,mix,f)
            close(p0,p)
            close(np.linalg.norm(c)**2,1/d)
            seed = gate.block(h)
            close(seed,sqrt(p)*c.conj().T@h)
            q = np.linalg.norm(seed)**2
            close(q,p/d**2)
            g = seed/sqrt(q)
            alpha = phase(f@h.conj())
            val = mix.check(data,alpha[:,None]*g/sqrt(len(f)))
            close(val,1/d)
            T = d**3//r
            paid = val*price(q,T)
            assert paid>=val/2-TOL
            # Try a separate coordinate seed, including the zero-flag case.
            prob = np.linalg.norm(gate.block(np.eye(d)[0]))**2
            close(prob,1/d**2 if not j else 0)
            if j:
                close(price(prob,T),0)
                count += 1
        assert count==d//r-1
        print("partition",side,r,"unseen",p*p/r,"block",q,
              "conditional",val,"paid",paid,"tries",T,"zeroes",count)


def no_fit(side):
    data,mix,f,_,_ = skew(side)
    gate = Gates(data,mix,f)
    p,c,rho,_ = pullback(data,mix,f)
    # The public label order repeats each of these 32 vectors eight
    # times up to target phase. Keep all words for checking the moments.
    h = f.copy()
    b = h@c.conj()
    q = p*np.sum(abs(b)**2,axis=1)
    h2 = np.linalg.norm(c)**2
    t = np.trace(rho@c@c.conj().T).real
    close(q.mean(),p*t)
    assert t>=h2**2-TOL
    # Controlled real and imaginary sign over the actual report.  Use
    # two representatives covering the two possible length classes.
    for x in (0,1):
        row = x<<3
        seed = gate.block(h[row])
        close(seed,sqrt(p)*b[row])
        z = f@h[row].conj()
        out = [mix.check(data,alpha[:,None]*seed/sqrt(len(f))) for alpha in two_coins(z)]
        mean = mix.check(data,(z/4)[:,None]*seed/sqrt(len(f)))
        close(mean,(q[row]/sqrt(p)/4)**2)
        assert np.mean(out)>=mean-TOL
    print("baseline",side,"mean flag",q.mean(),"input moment",t,"trace purity",h2)



def mixed_flags(side,d=8):
    """Exact mean on a finite orbit with zero, weak and strong directions."""
    k = d.bit_length()-1
    data = File(k,side)
    f = data.target[:,None]*np.eye(d)[data.labels]
    # 1/2 uniform-magnitude direction, 1/2 independent uniform coordinate.
    seeds = np.vstack([np.eye(d),np.exp(2j*np.pi*np.outer(np.arange(d),np.arange(d))/d)/sqrt(d)])
    close(seeds.T@seeds.conj()/len(seeds),np.eye(d)/d)
    cm = .5*(1/d+1/sqrt(d))
    for r in (1,2,4):
        p = r/d
        mix = GroupMixer(k,r.bit_length()-1,d//r-1)
        gate = Gates(data,mix,f)
        depth = d**3//r
        weights,amplitudes,hits = [],[],[]
        for h in seeds:
            seed = gate.block(h)
            q = np.linalg.norm(seed)**2
            weights.append(q)
            if q<TOL:
                amplitudes.append(0.)
                hits.append(0.)
                continue
            g = seed/sqrt(q)
            y = f@h.conj()
            rule = phase(y)
            v = rule[:,None]*g/sqrt(len(f))
            val = mix.check(data,v)
            amp = mix.forward(v)[side,0]
            close(abs(amp)**2,val)
            amplitudes.append((sqrt(q)*amp).real)
            hits.append(val*price(q,depth))
        close(np.mean(weights),p/d**2)
        close(np.mean(amplitudes),cm*sqrt(p)/d)
        assert sum(np.array(weights)<TOL)==d-r
        bound = np.mean(amplitudes)**2/(np.mean(weights)+1/depth)
        assert np.mean(hits)>=bound-TOL
        print("heterogeneous",side,r,d-r,"lower",bound,"actual",np.mean(hits))


if __name__=="__main__":
    for side in (0,1):
        first(side)
        trained(side)
        partition(side)
        no_fit(side)
        mixed_flags(side)
