"""The work circuit and the terminal mixer have the same ordered SAT input."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from counting_early_verifier_queries_for_a_single_report_phase import Oracle, close
from using_a_fixed_verifier_mixer_after_erasing_the_report_work import signed


def clauses(side,body,seed=0):
    """t,b,z,x control the monitor, v is the pin, d the activation bit."""
    t = 1-2*side
    core = [r for r in signed(1,side) if set(r)!={t,2,-4}]
    assert len(core)==7
    rng = Random(91843+seed+side)
    other = core+list(body)
    return tuple(tuple(rng.sample(r,3)) for r in
                 [(-4,2,5),(-4,2,-5)] + rng.sample(other,len(other)))


def majority(side,n,ops,output,extra=True):
    """An AND circuit with complemented signed edges. Ordinary inputs are 1..n."""
    assert n>=1
    body = []
    def emit(*lits):
        t = 1-2*side
        row = list(dict.fromkeys(lits))
        if any(-i in row for i in row):
            return
        assert 1<=len(row)<=3
        body.append(tuple(row+[2,t][:3-len(row)]))
    # d is 6, s is 7. All input and auxiliary names follow them.
    for y in range(7,n+8):
        emit(6,-y)
    if extra:
        for y in range(8,n+8):
            emit(-7,-y)
        emit(-7,-5)
    else:
        emit(-7)
    signals = list(range(8,n+8))
    def lit(k):
        assert k and abs(k)<=len(signals)
        return signals[abs(k)-1]*(1 if k>0 else -1)
    def gate(l,r,out):
        emit(-out,l)
        emit(-out,r)
        emit(out,-l,-r)
    for i,j in ops:
        l,r = lit(i),lit(j)
        # Reset every physical gate name to zero at the zero input.
        out = (8+len(signals)) * (-1 if l<0 and r<0 else 1)
        gate(l,r,out)
        signals.append(out)
    y = lit(output)
    fired = 8+len(signals)
    gate(6,-7,fired)
    emit(-fired,-5,y)
    emit(-fired,5,-y)
    return clauses(side,set(body),seed=n+output)


def density(rows,depth):
    """One-sided estimate by restricted clauses, uniform over all free bits."""
    if not rows:
        return F(1)
    probe = min(rows,key=len)
    if not probe or not depth:
        return F(0)
    names = tuple(map(abs,probe))
    ret = 0
    for bits in product((False,True),repeat=len(names)):
        chosen = {x if v else -x for x,v in zip(names,bits)}
        if not chosen.intersection(probe):
            continue
        reduced = [tuple(l for l in r if -l not in chosen)
                   for r in rows if not chosen.intersection(r)]
        ret += density(reduced,depth-1)
    return F(ret,1<<len(names))


def estimate(rows,a,depth):
    # Uniform density conditional on pin a. Keep isolated, unread variables.
    pos = 5 if a else -5
    return density([tuple(l for l in r if l!=-pos) for r in rows
                    if pos not in r],depth)


def butterfly(table):
    """Walsh transform on the seed, trailing columns left alone."""
    data = table.copy()
    h = 1
    while h < len(data):
        pairs = data.reshape(-1,2,h*data.shape[1])
        u,v = pairs[:,0].copy(),pairs[:,1].copy()
        pairs[:,0],pairs[:,1] = u+v,u-v
        h *= 2
    return data/np.sqrt(len(data))


class Received:
    """Only rows. Recreate all phase inputs and the reversible comparison."""
    def __init__(self,rows):
        self.rows = rows
        vars_ = set()
        for r in rows:
            support = set(map(abs,r))
            assert len(support)==3
            vars_.update(support)
        n = len(vars_)
        assert vars_==set(range(1,n+1))
        seen = {1}
        for _ in range(n):
            for r in rows:
                if seen.intersection(map(abs,r)):
                    seen.update(map(abs,r))
        assert seen==vars_
        self.n = n
        self.k = n-3
        self.words = np.arange(1<<n)
        fail = np.array([np.logical_and.reduce(
            [((self.words>>(abs(t)-1))&1)==(t<0) for t in row]) for row in rows])
        self.good = ~fail.any(axis=0)
        monitor, = (r for r in rows if set(map(abs,r))=={1,2,3})
        self.sign = int(-1 in monitor)
        # Exactly the four rows at the wrong t determine relative sign.
        wrong = [i for i,r in enumerate(rows) if set(map(abs,r))=={1,2,4}
                 and ((-1 in r)!=bool(self.sign))]
        assert len(wrong)==4
        relative = fail[wrong].any(axis=0)
        assert np.array_equal(relative,(self.words&1)^self.sign)
        self.u = (1j)**relative / np.sqrt(len(self.words))
        self.keys = np.packbits(fail.T,axis=1)
        pair = self.words[(self.words&2)>0]
        assert np.array_equal(self.keys[pair],self.keys[pair^4])
        # The only two exceptional reports are singleton masks 0 and 1.
        alone = fail.sum(axis=0)==1
        masks = [alone&fail[a] for a in range(2)]
        self.counts = []
        for a,hits in enumerate(masks):
            valid = self.good&((self.words>>4&1)==a)
            assert np.array_equal(valid,hits[self.words^8])
            self.counts.append(int(valid.sum()))
        assert self.good[self.sign] and self.good[self.sign+16]
        assert not np.any(self.good & ((self.words&1)!=self.sign))
        # Deterministic comparison. Three of the six disjoint ordinary
        # failures win. On their complement, the two equal-size slices vote
        # with z and the opposite pin. Only singleton marks change the vote.
        six = [i for i,r in enumerate(rows) if set(map(abs,r))=={1,2,4}]
        mon = rows.index(monitor)
        assert len(six)==6
        ordinary = fail[six].any(axis=0)
        clean = np.where(ordinary, fail[six[:3]].any(axis=0),
                         np.where(fail[0]|fail[1],fail[0],fail[mon]))
        assert 2*clean.sum()==len(clean)
        pure = clean ^ (masks[0]|masks[1])
        self.pure = pure.astype(int)
        coin = np.repeat([0,1],len(self.words))
        out = np.where(np.tile(masks[0],2),0,np.where(np.tile(masks[1],2),1,coin))
        self.p = F(int(out.sum()),len(out))
        assert self.p==F(1,2)+F(self.counts[1]-self.counts[0],2<<n)
        self.use(out)

    def deterministic(self):
        self.p = F(int(self.pure.sum()),len(self.words))
        assert self.p==F(1,2)+F(self.counts[1]-self.counts[0],1<<self.n)
        self.use(self.pure)

    def use(self,out):
        # Scratch r = 2*out-wire + copied bit. Apply U_f, CX, U_f.
        i = np.arange(4)[None,:]
        self.perm = i ^ ((i>>1)^out[:,None])
        self.dim = 4*len(out)

    def S(self,w):
        u = butterfly(w.reshape(-1,4))
        return butterfly(np.take_along_axis(u,self.perm,axis=1)).ravel()

    def verify(self,state):
        return (abs(state[self.good])**2).sum(axis=0)

def check(file,rng,dense=False):
    n = file.n
    d = file.dim
    z = np.zeros(d)
    z[0] = 1
    xi = file.S(z)
    close(file.S(xi),z)
    phase = {}
    arbitrary = np.array([phase.setdefault(bytes(v),rng.choice([1,-1j,-1,1j]))
                          for v in file.keys])/np.sqrt(len(file.words))
    def reader(u):
        # The two possible word unitaries, followed by the actual verifier.
        # Columns on distinct work values are orthogonal even after the test.
        weighted = file.verify(Oracle(file,2,0).forward(np.stack([u,u],axis=1)))
        close(weighted[1],0)
        def score(w):
            g = file.S(w)
            total = np.vdot(g,g).real
            prob = abs(g[0])**2
            ret = weighted[0]*prob+weighted[1]*(total-prob)
            if dense:
                joint = Oracle(file,d,0).forward(np.outer(u,g))
                close(file.verify(joint).sum(),ret)
                assert not joint[file.good & ((file.words&1)!=file.sign)].size
            return ret
        return score
    verified = reader(file.u)
    scrambled = reader(arbitrary)
    close(verified(xi),1)
    close(verified((z+np.roll(z,1))/np.sqrt(2)),.5)
    for a,g in enumerate((1-file.p,file.p)):
        x = float(g)
        e = np.roll(z,a)
        close(xi[a],x)
        close(verified(e),x*x)
        assert scrambled(e)<=x*x+1e-10
        keep = (np.arange(d)&1)==a
        close(verified(xi*keep/np.sqrt(x)),x)
        v = file.S(np.where(keep,1j,1)*xi)
        v[0] *= 1j
        q = file.S(v)
        failed = np.vdot(q[~keep],q[~keep]).real
        close(failed,(1-x)*(1-2*x)**2)
        price = verified(q*keep)
        close(price,x*(1-failed))
        fallback = price+failed*verified(e)
        if g>=F(1,2):
            assert price>.5-1e-10 and fallback>.5-1e-10
        else:
            assert price<.5 and fallback<.5
    for depth in (0,1,3,5,n):
        est = [estimate(file.rows,a,depth) for a in range(2)]
        actual = [F(k,1<<(n-1)) for k in file.counts]
        delta = F(7,8)**depth
        for c,v in zip(est,actual):
            assert c<=v<=c+delta
        bit = int(est[1]>est[0])
        assert (1-file.p,file.p)[bit]>=F(1,2)-delta/2
        if depth==n:
            assert actual==est


def main():
    rng = Random(1732)
    cases = Counter()
    for side in range(2):
        for missing in ((0,),(1,),(0,1)):
            rows = clauses(side,[(-6,2,5 if a==0 else -5) for a in missing])
            f = Received(rows)
            check(f,rng,dense=True)
            fair = f.p
            f.deterministic()
            check(f,rng,dense=True)
            cases["dense"] += 1
            print("six-bit",side,missing,f.counts,fair,f.p)
        programs = [
            (1,[],1), (1,[],-1),
            (2,[(1,2)],3), (2,[(-1,-2)],-3),
            (2,[(1,-2),(-1,2),(-3,-4)],-5),
            (3,[(1,2),(1,3),(2,3),(-4,-5),(7,-6)],-8),
        ]
        for n,ops,out in programs:
            def evaluate(bits):
                values = list(bits)
                def read(i):
                    return values[abs(i)-1]^(i<0)
                for a,b in ops:
                    values.append(read(a)&read(b))
                return read(out)
            sat = sum(map(evaluate,product((0,1),repeat=n)))
            for extra in (False,True):
                f = Received(majority(side,n,ops,out,extra))
                assert f.counts==[1+(1<<n)-sat+extra,1+sat]
                check(f,rng)
                f.deterministic()
                check(f,rng)
                cases["count"] += 1
                cases["max variables"] = max(cases["max variables"],f.n)
                if extra:
                    assert f.p!=F(1,2) and (f.p>F(1,2))==(sat>(1<<(n-1)))
                if side==1:
                    print("vote",n,sat,extra,f.n,f.counts,f.p)
    print(dict(cases))


if __name__=="__main__":
    main()
