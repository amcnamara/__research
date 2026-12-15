"""Count the mixer as the oracle. The signed verifier is still public."""
from math import asin, ceil, cos, pi, sin, sqrt

import numpy as np

from using_a_fixed_verifier_mixer_after_erasing_the_report_work import (
    File, H, X, TARGET, TOL, axis, close, phase
)

from paying_for_verifier_calls_to_learn_the_successful_report_directions import (
    Gates, GroupMixer, skew, two_coins
)

Z = np.diag([1.,-1.])


class Oracle:
    def __init__(self,file,d,j):
        self.n = 1<<file.k
        self.d = d
        self.k = file.k
        self.j = j
        self.file = file
        self.calls = 0

    def act(self,incoming,rev=False):
        self.calls += 1
        # H on each ordinary control versus the z alias obstruction.
        a = axis(incoming,0,TARGET.conj().T if rev else TARGET)
        b = axis(a,1,X@Z if rev else Z@X)
        b = axis(b,2,H@X if rev else X@H)
        for bit in range(1,3+self.k):
            a = axis(a,bit,H)
            if bit>=3:
                b = axis(b,bit,H)
        return np.where((np.arange(self.d)==self.j)[None,:],a,b)

    def forward(self,state):
        return self.act(state)

    def inverse(self,state):
        return self.act(state,True)

    def reader(self,state):
        return self.file.verify(self.forward(state))


def seed(k):
    """The relative mixer has eigenvalue -1 here."""
    state = np.array([1,0],complex)
    plus = np.array([cos(pi/8),sin(pi/8)])
    minus = plus*np.array([1,-1])
    for new in [minus,[1,0]]+[plus]*k:
        state = np.kron(new,state)
    close((X@Z@H)@minus,-minus)
    close(H@plus,plus)
    return state


def exact(file,d,j,budget):
    oracle = Oracle(file,d,j)
    reference = Oracle(file,d,None)
    theta = asin(1/sqrt(d))
    Q = min(budget,ceil(pi/(4*theta)-.5-1e-12))
    angle = min(theta,pi/(4*Q+2))
    ratio = 1. if theta-angle<1e-12 else sqrt(d)*sin(angle)
    start = np.r_[np.full(d,ratio/sqrt(d),complex),sqrt(1-ratio**2)]
    # Last amplitude bypasses each controlled call.
    initial = seed(file.k)
    u = start
    for _ in range(Q):
        q = initial[:,None]*u[None,:d]
        y = reference.inverse(oracle.forward(q))
        predicted = q.copy()
        predicted[:,j] *= -1
        close(y,predicted)
        v = np.r_[initial.conj()@y,u[-1]]
        u = 2*start*np.vdot(start,v)-v
        close(np.linalg.norm(u),1)
    close(abs(u[j])**2,sin((2*Q+1)*angle)**2)
    close(u[-1],0)
    assert oracle.calls==Q
    prepared = file.target[:,None]*u[None,:d]/sqrt(len(file.words))
    actual = oracle.reader(prepared)
    assert oracle.calls==Q+1
    close(actual.sum(),abs(u[j])**2)
    close(np.delete(actual,j),0)
    return actual.sum()


def basic():
    for side in (0,1):
        for d in (2,4,8,16,32,64):
            file = File(2,side)
            rng = np.random.default_rng(79123+side+d)
            v = rng.standard_normal((len(file.words),d))+1j*rng.standard_normal((len(file.words),d))
            cap = ceil(pi/(4*asin(1/sqrt(d)))-.5-1e-12)
            vals = np.zeros((d,cap+2))
            plain = file.target[:,None]*np.ones(d)/sqrt(len(file.words)*d)
            # Extra arbitrary phases on a table consistent under every
            # hidden alias. The monitor at b=0 may add restrictions.
            left = np.exp(2j*pi*rng.random(len(file.words)))
            mask = file.words[(file.words&2)!=0]
            left[mask] = left[mask&~4]
            probe = left[:,None]*np.ones(d)/sqrt(d*len(left))
            # Extra raw access to the hidden bit violates report equality.
            bypass = ((-1)**((file.words>>2)&1))[:,None]*plain
            for j in range(d):
                m = Oracle(file,d,j)
                close(m.inverse(m.forward(v)),v)
                diff = m.reader(plain)
                close(diff.sum(),1/d)
                close(diff[j],1/d)
                close(np.delete(m.reader(probe),j),0)
                close(m.reader(bypass).sum(),(1-1/d)/2)
                # Reading the visible equality condition directly.
                public = file.target[:,None]*np.eye(d)[j]/sqrt(len(file.words))
                close(m.reader(public).sum(),1)
                for step in range(cap+2):
                    vals[j,step] = exact(file,d,j,step)
            close(vals,vals[0:1])
            close(vals[:,-2:],1)
            print("hidden",side,d,cap,np.round(vals[0],7))


class Lift:
    """One flagged preparation or its inverse costs M once each way."""
    def __init__(self,data,mix,f,h,dead):
        self.data = data
        self.gates = Gates(data,mix,f)
        w = f@h.conj()/sqrt(len(f))
        self.gamma = np.linalg.norm(w)**2
        assert self.gamma>0
        w = w/sqrt(self.gamma)
        # A dense exact state-preparation proxy for the normalized word.
        # Use its phase-preserving rank-one Householder representation.
        self.phi = w[0]/abs(w[0]) if abs(w[0])>1e-14 else 1.
        a = w.copy()
        a[0] += self.phi
        self.t = a/np.linalg.norm(a)
        self.accept = data.good.copy()
        if dead:
            self.accept &= ((data.words&1)!=data.sign)
        self.calls = 0
        self.zero = np.zeros((2,len(f),len(h)),complex)
        self.zero[0,0,0] = 1
        close(self.wave(self.zero[0],False)[:,0],w)

    def wave(self,v,rev):
        z = self.phi.conjugate() if rev else self.phi
        amp = np.einsum("i,ij->j",self.t.conj(),v)
        return -z*(v-2*np.outer(self.t,amp))

    def act(self,v,rev=False):
        # Run M on both values of the flag, a single multiplexed call.
        before = self.wave if rev else self.gates.G
        after = self.gates.G if rev else self.wave
        u = np.stack([self.gates.m.forward(before(x,False)) for x in v])
        u[:,~self.accept] = u[::-1,~self.accept]
        self.calls += 2
        return np.stack([after(self.gates.m.inverse(x),True) for x in u])


def random_cap(q,L):
    """Mean of direct branch and uniform j=0,...,L-1. No division at zero."""
    theta = asin(sqrt(q))
    x = np.sin((2*np.arange(L)+1)*theta)**2
    if 0<q<1:
        close(x.mean(),.5-sin(4*L*theta)/(4*L*sin(2*theta)))
    ans = .5*(q+x.mean())
    assert q<=16*(q+1/L**2)*ans+TOL
    return ans


def replay(data,mix,f,h,depth,dead=False):
    g = Lift(data,mix,f,h,dead)
    v = g.act(g.zero)
    q = np.linalg.norm(v[0,0])**2
    if q<TOL:
        q = 0.
    if q>1-TOL:
        q = 1.
    expected = random_cap(q,depth)
    swap = g.gates.block(h,dead)
    close(sqrt(g.gamma)*v[0,0],swap)
    theta = asin(sqrt(q))
    # Every prefix of the longest simulation is a possible final iterate.
    result = []
    for j in range(depth):
        close(np.linalg.norm(v),1)
        a = v[0,0]
        event = np.linalg.norm(a)**2
        close(event,sin((2*j+1)*theta)**2)
        if q>0:
            close(a,sin((2*j+1)*theta)*swap/sqrt(q*g.gamma))
        result.append(event)
        assert g.calls==4*j+2
        if j+1<depth:
            v[0,0] *= -1
            initial = g.act(v,True)
            initial *= -1
            initial[0,0,0] *= -1
            v = g.act(initial)
    close(expected,.5*(q+np.mean(result)))
    assert g.calls==4*depth-2
    return g.gamma,q,expected,swap


def transfers(side):
    data = File(1,side)
    d = 8
    h = np.ones(d)/sqrt(d)
    f = data.target[:,None]*h
    for j in range(d):
        m = Oracle(data,d,j)
        gate = Gates(data,m,f)
        start = gate.start()
        succ = gate.prepare()[0]
        c = start.T@succ.conj()*sqrt(d)
        close(c,np.outer(h,np.eye(d)[j]))
        for dead in (False,True):
            gamma,q,paid,swap = replay(data,m,f,h,4,dead)
            close(gamma,1)
            if dead:
                close(q,0)
                close(paid,0)
                continue
            close(q,1/d)
            # Measure the trained label, use it even at the terminal call.
            g = swap/sqrt(q)
            close(g,np.eye(d)[j])
            val = m.reader(data.target[:,None]*g/sqrt(len(f))).sum()
            close(val,1)
    print("hidden charged",side,random_cap(1/d,4),"calls",14)

    # Same signed partitions as in the paid training check. Both uniform
    # and coordinate seeds, including valid seeds giving zero probability.
    d = 8
    data = File(3,side)
    f = data.target[:,None]*np.eye(d)[data.labels]
    for a in range(4):
        r = 1<<a
        mix = GroupMixer(3,a,d//r-1)
        L = 1
        while L*L<2*d*d/r:
            L *= 2
        h = 1j**np.arange(d)/sqrt(d)
        gamma,q,paid,swap = replay(data,mix,f,h,L)
        close(gamma,1/d)
        close(q,r/d**2)
        result = mix.check(data,phase(f@h.conj())[:,None]*swap/sqrt(q*gamma*len(f)))
        close(result,1/d)
        _,blank,_,_ = replay(data,mix,f,np.eye(d)[0],L)
        close(blank,0. if r<d else 1/d)
        print("partition",side,r,"raw flag",gamma*q,"new",q,
              "paid",paid*result,"calls",4*L-2)

    data,mix,f,h,_ = skew(side)
    gamma,q,paid,swap = replay(data,mix,f,h,64)
    close(gamma,5/8)
    close(q,1/1280)
    hit = np.mean([mix.check(data,z[:,None]*swap/sqrt(q*gamma*len(f)))
                   for z in two_coins(f@h.conj())])
    print("off diagonal",side,q,"verified",hit*paid,"calls",254)


def cap_grid():
    worst = 1
    for L in (2,4,8,16,32,64,128):
        for j in range(4097):
            q = j/4096
            value = random_cap(q,L)
            if q>0:
                worst = min(worst,value/min(L*L*q,1))
    print("minimum ratio on grid",worst)


if __name__=="__main__":
    basic()
    for side in (0,1):
        transfers(side)
    cap_grid()
