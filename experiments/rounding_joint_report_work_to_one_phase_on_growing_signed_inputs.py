"""Coherent report products via four real coordinates, and scalar attempts.

Little endian within each group. Lexicographic products use the earliest
group as the high digit, separately on controls and targets. No word,
work dimension or unmarked signs in the emitted signed input.
"""
from dataclasses import dataclass
from functools import reduce
from itertools import product
from math import sqrt
from random import Random

import numpy as np

import testing_retained_work_on_the_full_failure_report_for_two_targets as parent

TOL = 3e-12


def check(a,b):
    assert np.max(np.abs(a-b))<TOL


def symmetric(sign):
    # A distinct three-site report for every (x,y,c), plus the monitors.
    rows = [(-1 if sign&1 else 1)*s for s in (1,-1)]
    targets = [(rows[a], (-2 if sign&2 else 2)*b, c)
               for a,b,c in product((0,1),(1,-1),(5,-5)) if (a,b,c)!=(0,1,5)]
    real = targets+list(parent.BASE[2:8])
    Random(421+sign).shuffle(real)
    return tuple(real)


def representation(rows):
    # Public target pair, two local templates. Use the 5-bit public solver.
    fail = [parent.failures(rows,x) for x in range(32)]
    w, = [i for i,y in enumerate(fail) if not y]
    if len(rows)==9:
        names, order = parent.read(rows)
        v = parent.prepare(rows,names,order,"qubit")[0][:,:,0]
    else:
        assert len(rows)==13
        # Decode the two bits from named failures on sites 1,2,5.
        pos = [i for i,c in enumerate(rows) if set(map(abs,c))=={1,2,5}]
        assert len(pos)==7
        seen = {tuple(int(j<0) for j in sorted(rows[i],key=abs)):i for i in pos}
        left, = set(product(range(2),repeat=3))-set(seen)
        table = {**{(i,):p for p,i in seen.items()},():left}
        v = []
        for y in fail:
            x,t,_ = table[tuple(i for i in pos if i in y)]
            v.append(np.eye(2)[x]*(1j**t))
        v = np.asarray(v)
    lookup = {}
    for key,row in zip(fail,v):
        check(lookup.setdefault(key,row),row)
    return w,np.ascontiguousarray(v).view(float).reshape(8,4,4)


@dataclass
class Group:
    rows: tuple

    def __post_init__(self):
        self.w,self.v = representation(self.rows)
        self.d = np.einsum("sx,uxi->usi",parent.WALSH/2,self.v)
        t = np.linalg.norm(self.d,axis=2)
        self.p = (t*t).mean(axis=0)
        self.h = self.d/np.where(t==0,1,t)[:,:,None]
        self.h[t==0,0] = 1
        self.mu = t/np.sqrt(self.p*8)
        check(np.linalg.norm(self.v,axis=2),1)
        check(np.linalg.norm(self.h,axis=2),1)
        check(np.linalg.norm(self.mu,axis=0),1)
        self.success = (sum(np.sqrt(self.p))/2)**2
        self.blocks = []
        g = np.eye(8)[self.w//4]
        for j,row in enumerate(self.mu.T):
            d = row+g
            block = (-1)**(1+(j&self.w).bit_count())*(
                np.eye(8)-2*np.outer(d,d)/(d@d))
            check(block@row,g*(-1)**((j&self.w).bit_count()))
            check(block.T@block,np.eye(8))
            self.blocks.append(block)


def mul(x,y):
    a,b,c,d = np.moveaxis(x,-1,0)
    e,f,g,h = np.moveaxis(y,-1,0)
    return np.stack([a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                     a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e],axis=-1)


def combine(left,right):
    return mul(left[:,None,:,None],right[None,:,None,:]).reshape(-1,left.shape[1]*4,4)


def cells(groups,attr):
    return reduce(combine,[getattr(g,attr) for g in groups])


def coordinate(x,j):
    return x[...,2*j]+1j*x[...,2*j+1]


def split(z,sign):
    r = np.minimum(1,np.abs(z))
    # Near zero, replace the mean by zero while keeping modulus one.
    u = np.where(r<1e-13,1.,z/np.where(r<1e-13,1,np.abs(z)))
    r = np.where(r<1e-13,0.,r)
    return u*(r+1j*sign*np.sqrt(1-r*r))


def conflict(groups):
    v = groups[0].v.reshape(32,4)
    a,b,c,d = v[[0,0,8,9]]
    mean = np.mean([mul(a,e*b)@mul(c,e*d) for e in product((-1,1),repeat=4)])
    check((a@c)*(b@d),-1/3)
    check(mul(a,b)@mul(c,d),1/3)
    check(mean,-1/3)
    print("cross pair", (a@c)*(b@d),mul(a,b)@mul(c,d),mean)


def kron(xs):
    return reduce(np.kron,xs)


def signed_marks(groups,nu,nt):
    # Independent literal scan, without using the known answer.
    mask = np.ones((nu,nt),dtype=bool)
    ctrl = np.arange(nu)[:,None]
    tgt = np.arange(nt)[None,:]
    for j,g in enumerate(reversed(groups)):
        local = ((ctrl>>(3*j))&7)*4+((tgt>>(2*j))&3)
        good = np.array([not parent.failures(g.rows,x) for x in range(32)])
        mask &= good[local]
    assert np.count_nonzero(mask)==1
    return mask

def scalar_trial(groups,first,last,mask):
    check(np.abs(first),1)
    check(np.abs(last),1)
    walsh = kron([parent.WALSH]*len(groups))
    p = (first@walsh)/sqrt(first.size)
    p *= last.conj()
    for s in range(p.shape[1]):
        b = p[:,s].reshape((8,)*len(groups))
        for i,g in enumerate(groups):
            b = np.moveaxis(np.tensordot(g.blocks[(s//(4**(len(groups)-1-i)))%4],
                                        b,axes=(1,i)),0,i)
        p[:,s] = b.ravel()
    out = p@walsh
    check(np.linalg.norm(out),1)
    # Unprepare both arms with the original seed and table.
    rev = out@walsh
    for s in range(p.shape[1]):
        b = rev[:,s].reshape((8,)*len(groups))
        for i,g in enumerate(groups):
            b = np.moveaxis(np.tensordot(g.blocks[(s//(4**(len(groups)-1-i)))%4].T,
                                        b,axes=(1,i)),0,i)
        rev[:,s] = b.ravel()
    check(((rev*last)@walsh)*first.conj(),1/sqrt(first.size))
    live, = out[mask]
    for bit in (0,1):
        wrong = ((np.arange(out.shape[1])^groups[-1].w)&(1<<bit))!=0
        assert not mask[:,wrong].any()
    return live


def phase_trials(groups):
    f = cells(groups,"v")
    h = cells(groups,"h")
    mu = kron([g.mu for g in groups])
    probs = kron([g.p for g in groups])
    check(np.linalg.norm(f,axis=-1),1)
    check(np.linalg.norm(h,axis=-1),1)
    p = np.einsum("sx,uxi->usi",kron([parent.WALSH]*len(groups)),f)/sqrt(mu.size)
    check(p,(mu*np.sqrt(probs))[...,None]*h)
    check((p*p).sum(axis=(0,2)),probs)
    mask = signed_marks(groups,*mu.shape)
    # Multiply each normalized pair by the inverse quaternion of h,
    # sending it to (1,0) in C². The control preparation then factors.
    inverse = h*np.array([1,-1,-1,-1])
    erased = mul(p,inverse)
    check(erased[:,:,0],mu*np.sqrt(probs))
    check(erased[:,:,1:],0)
    check(mul(erased,h),p)
    # Also check the actual coherent rotation is complex-linear: use
    # right multiplication in the C² convention q = z_1 + z_2*j.
    i = np.array([0.,1.,0.,0.])
    check(mul(mul(i,p),inverse),mul(i,erased))
    exact = np.prod([g.success for g in groups])
    phase = []
    for j,x,y in product((0,1),(-1,1),(-1,1)):
        a = split(coordinate(f,j),x)
        b = split(coordinate(h,j),y)
        phase.append(scalar_trial(groups,a,b,mask))
    check(np.mean(phase),sqrt(exact)/2)
    mean = np.mean(np.abs(phase)**2)
    assert mean>TOL+exact/4
    print("clauses",tuple(len(g.rows) for g in groups),
          "base",exact,"scalar mean",mean,"max",max(np.abs(phase)**2))
    return np.asarray(phase)


def contract(g, tail, n, direct=None):
    """Exact signed path counts for n saturated groups then one strict group."""
    from collections import Counter
    from functools import lru_cache
    check(g.v-g.v[0],0)
    check(g.h-g.h[0],0)
    check(g.mu,1/sqrt(8))
    check(g.success,1)

    def symbol(u):
        code = tuple(int(round(2*x)) for x in u)
        check(np.asarray(code)/2,u)
        assert sum(x*x for x in code)==4
        return code

    @lru_cache(None)
    def times(u,v):
        return symbol(mul(np.array(u)/2,np.array(v)/2))

    one = (2,0,0,0)
    labels = [(symbol(g.v[0,x]),symbol(g.h[0,s]),(-1)**((x&s).bit_count()))
              for x,s in product(range(4),repeat=2)]
    counts = {(one,one):1}
    for _ in range(n):
        more = Counter()
        for (u,v),m in counts.items():
            for a,b,sgn in labels:
                more[times(u,a),times(v,b)] += sgn*m
        counts = {k:v for k,v in more.items() if v}
        assert len(counts)<=8*24
    assert not any(parent.failures(x.rows,x.w) for x in [g]*n+[tail])
    amp = np.zeros(8,dtype=complex)
    for (u,v),count in counts.items():
        f = mul(np.asarray(u)/2,tail.v)
        h = mul(np.asarray(v)/2,tail.h)
        for index,(j,x,y) in enumerate(product((0,1),(-1,1),(-1,1))):
            z = split(coordinate(f,j),x)@parent.WALSH
            q = split(coordinate(h,j),y).conj()
            amp[index] += count/8**n*np.sum(z*q*tail.mu)/(4*sqrt(8))
    if direct is not None:
        check(amp,direct)
    check(amp.mean(),sqrt(tail.success)/2)
    hits = np.abs(amp)**2
    assert np.max(hits)<=tail.success+TOL
    print("saturated",n,"sites",5*(n+1),"signed",13*n+len(tail.rows),
          "nonzero codes",len(counts),"mean",hits.mean(),"peak",hits.max())


def tt_scores(groups,cores,attr):
    score = np.ones((1,1,1))
    for core,g in zip(cores,groups):
        y = getattr(g,attr)
        nxt = np.einsum('usd,rdb->usrb',y,core)
        score = np.einsum('xyr,usrb->xuysb',score,nxt).reshape(
            8*score.shape[0],4*score.shape[1],core.shape[2])
    return score[:,:,0]


def exhaustive_signs():
    # All eight sign entries of two cores at bond two.
    samples = []
    for seed in product((-1,1),repeat=8):
        a,b = np.asarray(seed).reshape(2,2,2)
        samples.append((a@b).ravel()/sqrt(2))
    v = np.array(samples)
    check(v.T@v/256,np.eye(4))
    for x in (np.ones(4)/2,np.array([1,0,0,1])/sqrt(2)):
        z = v@x
        assert np.mean(z**4)<=6+TOL
        print("exact sign population moments",np.mean(z**2),np.mean(z**4))


def sign_train(groups):
    assert len(groups)==2
    rng = np.random.default_rng(615)
    r = 13
    mask = signed_marks(groups,64,16)
    weights = kron([g.mu for g in groups])/4
    walsh = kron([parent.WALSH]*2)
    amp = []
    for _ in range(4):
        cores = [rng.choice([-1,1],(1,4,r))/sqrt(r),rng.choice([-1,1],(r,4,1))]
        x,y = [tt_scores(groups,cores,name) for name in ("v","h")]
        # A low cutoff exercises both sides of clipping. Bounds in the
        # note use a larger cutoff and the moment estimate for all seeds.
        for b in (1.,sqrt(24*13)):
            u,v = [np.clip(z/b,-1,1).astype(complex) for z in (x,y)]
            result = [scalar_trial(groups,split(u,m),split(v,n),mask)
                      for m,n in product((-1,1),repeat=2)]
            check(np.mean(result),np.sum((u@walsh/32)*v*weights))
            if b==1.:
                assert max(np.max(abs(x)),np.max(abs(y)))>1
            else:
                amp.append(float(np.mean(np.abs(result)**2)))
    print("four realized train means",amp)


if __name__=="__main__":
    a = Group(parent.emit(0,9))
    b = Group(parent.emit(3,9))
    c = Group(symmetric(1))
    d = Group(symmetric(2))
    conflict([a])
    for task in ([a,b],[a,c],[c,d],[d,c,b]):
        exact = phase_trials(task)
    contract(c,b,2,exact)
    contract(c,b,128)
    contract(c,b,129)
    exhaustive_signs()
    sign_train([a,b])
