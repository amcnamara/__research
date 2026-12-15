"""Erase a report register, keep the same mixer and score every work value.

Physical order t, b, z, x_1, ..., x_k, where t is the only target.
The mixer takes no pin.  Its controlled work unitaries depend on the input
label x, not on the failure-report accessor used before the mixer.
"""
from itertools import product
from math import comb, pi, sqrt
from random import Random

import numpy as np

H = np.array([[1,1],[1,-1]])/sqrt(2)
X = np.array([[0,1],[1,0]])
TARGET = (np.eye(2)-1j*X)/sqrt(2)
TOL = 2e-11


def close(x,y):
    assert np.max(np.abs(x-y))<TOL


def signed(k,sign):
    t = 1-2*sign
    rng = Random(654+7*k+sign)
    rows = [(t,2,-3)]
    for j in range(k):
        for s in product((-1,1),repeat=3):
            if s!=(1,1,1):
                rows.append((s[0]*t,s[1]*2,s[2]*(j+4)))
    return tuple(tuple(rng.sample(r,3)) for r in rng.sample(rows,len(rows)))


class File:
    def __init__(self,k,sign):
        self.rows = signed(k,sign)
        # Recover the orientation from the unique monitor on site three.
        tag, = (r for r in self.rows if set(map(abs,r))=={1,2,3})
        sign = int(-1 in tag)
        k,rest = divmod(len(self.rows)-1,7)
        assert not rest
        n = 1<<k
        self.words = np.arange(8*n)
        records = np.zeros((len(self.rows),8*n),dtype=np.uint8)
        for j,c in enumerate(self.rows):
            assert len(set(map(abs,c)))==3
            records[j] = np.logical_and.reduce(
                [((self.words>>(abs(t)-1))&1)==int(t<0) for t in c])
        self.good = ~records.any(axis=0)
        assert np.array_equal(self.words[self.good],np.array([sign]))
        self.sign = sign
        self.k = k
        keys = [bytes(r) for r in np.packbits(records.T,axis=1)]
        # Read the seven forbidden assignments of each group of three
        # names directly.  No lookup by the measured word is needed.
        bank = []
        for j in range(k):
            ids = [i for i,r in enumerate(self.rows) if j+4 in map(abs,r)]
            assert len(ids)==7
            bank.append(ids)
        # Actual table lookup as a function of the failure report alone.
        table = {}
        for word,key in enumerate(keys):
            x,t = 0,None
            for j,ids in enumerate(bank):
                hit = [i for i in ids if records[i,word]]
                if hit:
                    i, = hit
                    bit = int(-1 in self.rows[i])
                    x |= int(-4-j in self.rows[i])<<j
                else:
                    bit = sign
                if t is not None:
                    assert t==bit
                t=bit
            values = (x,t^sign)
            assert values==(word>>3, (word&1)^sign)
            assert table.setdefault(key,values)==values
            if word&2:
                assert key==keys[word^4]
        assert len(table)==5*n
        self.labels,relative = np.array([table[t] for t in keys]).T
        self.target = (1j)**relative

    def verify(self,state):
        # Sum all work probabilities, including labels other than zero.
        totals = (abs(state[self.good])**2).sum(axis=0)
        opposite = self.good & ((self.words&1)!=self.sign)
        assert not opposite.any()
        return totals


def columns(v):
    """Unitary taking the first work coordinate to each prescribed direction."""
    n,d = v.shape
    ref = np.zeros(d,dtype=complex)
    ref[0] = 1
    phase = np.ones(n,dtype=complex)
    np.divide(v[:,0],abs(v[:,0]),out=phase,where=abs(v[:,0])>0)
    t = v+phase[:,None]*ref
    a = -phase[:,None,None]*(np.eye(d)-2*t[:,:,None]*t[:,None,:].conj()/
                             np.sum(abs(t)**2,axis=1)[:,None,None])
    close(a[:,:,0],v)
    close(a.conj().transpose(0,2,1)@a,np.eye(d))
    return a


def axis(v,bit,gate):
    a = v.reshape(-1,2,2**bit,v.shape[-1])
    return np.einsum("st,atij->asij",gate,a).reshape(v.shape)


class Mixer:
    def __init__(self,v):
        self.n,self.d = v.shape
        self.v = v
        self.cols = columns(v)
        self.k = self.n.bit_length()-1
        assert self.n==1<<self.k

    def controls(self,p,inverse):
        # After undoing the local work map, label 0 gets all Hadamards.
        # Every other label gets the b flip and z Hadamard then flip.
        a,q = p[:,:1],p[:,1:]
        for bit in range(1,3+self.k):
            a = axis(a,bit,H)
        q = axis(q,1,X)
        q = axis(q,2,H@X if inverse else X@H)
        return np.concatenate([a,q],axis=1)

    def forward(self,p):
        q = axis(p,0,TARGET).reshape(self.n,8,self.d)
        r = np.einsum("xij,xui->xuj",self.cols.conj(),q)
        return self.controls(r.reshape(p.shape),False)

    def inverse(self,p):
        q = self.controls(p,True).reshape(self.n,8,self.d)
        r = np.einsum("xij,xuj->xui",self.cols,q)
        return axis(r.reshape(p.shape),0,TARGET.conj().T)

    def check(self,item,p):
        q = self.forward(p)
        close(self.inverse(q),p)
        close(np.sum(abs(q)**2),np.sum(abs(p)**2))
        prob = item.verify(q)
        close(prob[1:],0)
        return prob.sum()

    def check_original(self,item):
        source = item.target[:,None]*self.v[item.labels]/sqrt(8*self.n)
        close(self.check(item,source),1)
        for j in range(1,self.d):
            goal = np.zeros_like(source)
            goal[item.sign,j] = 1
            before = self.inverse(goal).reshape(self.n,2,2,2,self.d)
            close(before[:,:,0],0)
            close(before[:,0,1]+before[:,1,1],0)

    def scalar(self,item,g,rule=None):
        z = self.v@g.conj()
        if rule is None:
            alpha = phase(z)
        else:
            alpha = rule(z)
        state = (item.target*alpha[item.labels])[:,None]*g/sqrt(8*self.n)
        p = self.check(item,state)
        close(p,abs(np.vdot(z,alpha)/self.n)**2)
        return p


def phase(z):
    return np.divide(z,abs(z),out=np.ones_like(z),where=abs(z)>1e-15)

def tetra():
    w = np.exp(2j*pi*np.arange(3)/3)
    return np.array([[1,0]]+[[1/sqrt(3),z*sqrt(2/3)] for z in w],dtype=complex)


def grid(side):
    # Coordinates of a projective Haar vector in dimension two.
    p = (np.arange(side)+.5)/side
    angle = np.exp(2j*pi*(np.arange(side)+.5)/side)
    return np.stack([np.repeat(np.sqrt(p),side),
                     (np.sqrt(1-p)[:,None]*angle).ravel()],axis=1)


def amplitude_estimate(n):
    """Scratch-zero overlap after two coherent Hadamard test histograms.

    n independent copies of each quadrature are computed, a phase is
    applied to their mean, and the tests are run backwards.  The zero
    scratch projection gives a lower bound on the actual unconditioned
    acceptance.  The polar-transform cost in the note is separate.
    """
    def probabilities(v):
        p = np.clip((1+v)/2,0,1)
        return np.array([comb(n,j)*p**j*(1-p)**(n-j) for j in range(n+1)])
    def rule(z):
        t = np.arange(n+1)*(2/n)-1
        phases = phase(t[:,None]+1j*t[None,:])
        bits = np.einsum("ij,ix,jx->x",phases,probabilities(z.real),probabilities(z.imag))
        assert np.max(abs(bits))<=1+TOL
        return bits
    return rule


def adversarial_phase(item,mix):
    # Unrelated table: still satisfies the required alias. The other
    # accepted work columns would be possible if z were inspected.
    g = np.ones(mix.d)/sqrt(mix.d)
    angle = 0.23*item.labels+0.7*((item.words>>1)&1)
    alpha = np.exp(1j*angle)*item.target
    mix.check(item,alpha[:,None]*g/sqrt(len(alpha)))
    # Giving z to the phase unlocks an accepted nonzero work label.
    v = mix.cols[0,:,1]
    raw = item.target*(-1)**((item.words>>2)&1)
    out = item.verify(mix.forward(raw[:,None]*v/sqrt(len(raw))))
    close(out[1],1/(2*mix.n))
    # Changing the mixer also breaks the comparison on the same print.
    y = item.target[:,None]/sqrt(len(alpha))
    y = axis(y,0,TARGET)
    for bit in range(1,3+item.k):
        y = axis(y,bit,H)
    close(item.verify(y).sum(),1)


def run(sign):
    for k in (1,2,3,5):
        n = 2**k
        item = File(k,sign)
        mix = Mixer(np.eye(n,dtype=complex))
        mix.check_original(item)
        uniform = np.ones(n,dtype=complex)/sqrt(n)
        opt = mix.scalar(item,uniform)
        coord = mix.scalar(item,np.eye(n,dtype=complex)[0])
        close(opt,1/n)
        close(coord,1/n**2)
        adversarial_phase(item,mix)
        print("sign",sign,"basis",n,"clauses",len(item.rows),
              "maximum",round(opt,12),"coordinate",round(coord,12))
    item = File(2,sign)
    v = tetra()
    mix = Mixer(v)
    mix.check_original(item)
    adversarial_phase(item,mix)
    opt = (1+sqrt(3))**2/16
    for g in v:
        close(mix.scalar(item,g),opt)
    for g in grid(8):
        t = abs(v@g.conj())
        close(t@t,2)
        close(sum(t**4),4/3)
        assert mix.scalar(item,g)<opt
    for n in (8,32,128):
        paid = mix.scalar(item,v[0],amplitude_estimate(n))
        print("sign",sign,"tetra",round(opt,12),"tests",2*n,
              "uncomputed lower",round(paid,12))
    for bits in (2,4,6):
        side = 2**bits
        item = File(2*bits,sign)
        v = grid(side)
        mix = Mixer(v)
        mix.check_original(item)
        adversarial_phase(item,mix)
        g = np.array([1,0],dtype=complex)
        achieved = mix.scalar(item,g)
        other = mix.scalar(item,np.ones(2,dtype=complex)/sqrt(2))
        close(achieved,(sum(np.sqrt((np.arange(side)+.5)/side))/side)**2)
        print("sign",sign,"grid",side,"clauses",len(item.rows),
              "two fixed directions",round(achieved,12),round(other,12))


if __name__=="__main__":
    run(0)
    run(1)
