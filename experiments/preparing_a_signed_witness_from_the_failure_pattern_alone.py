"""What a signed failure pattern alone buys before an X-controlled mixer.

No state-preparation chart from the generator is supplied. The small tests
contract every local raw address. Larger optimizers are priced analytically.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import sqrt
from random import Random

import numpy as np

from coupling_dependent_reveal_sets_to_a_verified_signed_output import (
    HALF, THREE, Public, false, forced, indexed, print_case, read, report,
    ring, term, transport, unit_solution,
)
from preparing_a_verified_witness_from_the_signed_public_input import (
    H, clock, emit, recover,
)

P = F(509,1024)
G = complex(-121,sqrt(1235))/126
J = -(9+7*G)/3


def hogg():
    """The structured unary case, followed by the same four clock bins."""
    rx = (np.eye(2) - 1j*np.fliplr(np.eye(2)))/sqrt(2)
    mixer = np.kron(np.kron(rx,rx),np.kron(rx,rx))
    for w in range(16):
        phases = np.array([1j**((x^w).bit_count()) for x in range(16)])
        assert abs((mixer @ phases)[w]/4 - 1) < 1e-12


def direct(rows,sign):
    solver = Public(max(abs(t) for c in rows for t in c))
    b, trials = forced(solver,solver.mask(rows),0)
    assert b==sign and trials[1-b][0]=='empty'
    word = dict(enumerate(trials[b][1],1))
    assert word==unit_solution(rows,b)
    return word


def contract(psi,measured,rest,word,rows,sign):
    """Rows of psi are X labels, columns the other sites before erasure.
    Apply and invert a separate Householder with a phase in each label.
    The untouched sites are plus states, set by H and a fixed flip.
    """
    dim = 2**len(measured)
    w = sum(word[l]<<j for j,l in enumerate(measured))
    a = sum(word[l]<<j for j,l in enumerate(rest))
    target = np.zeros(2**len(rest),dtype=complex)
    target[a] = 1
    coeff = np.zeros(dim,dtype=complex)
    for s,row in enumerate(psi):
        size = np.linalg.norm(row)
        assert size>0
        phase = row[a]/abs(row[a]) if abs(row[a])>0 else 1.
        v = row/size + phase*target
        def reflect(x):
            return x - v*(2*np.vdot(v,x)/np.vdot(v,v))
        new = reflect(row)*(-phase.conjugate()*term(s,w))
        assert np.linalg.norm(new-target*size*term(s,w)) < 1e-12
        assert np.linalg.norm(reflect(-phase*term(s,w)*new)-row)<1e-12
        coeff[s] = new[a]
    assert abs(np.linalg.norm(coeff)-1)<1e-12
    amps = np.array([sum(term(s,y)*coeff[s] for s in range(dim))/sqrt(dim)
                     for y in range(dim)])
    assert max(abs(amps.imag)) < 1e-12
    good = []
    for y in range(dim):
        x = word | {l:(y>>j)&1 for j,l in enumerate(measured)}
        ok = all(any(not false(t,x) for t in c) for c in rows)
        assert ok==(y==w)
        good.append(ok)
    wrong = clock(amps.real,np.array(good)&(word[1]!=sign),4)
    assert wrong==0.
    return abs(amps[w])**2,clock(amps.real,np.array(good),4)


def encode(word,sites):
    return sum(word[l]<<k for k,l in enumerate(sites))


def same_full_report(rows,word,ls,ctrl):
    """Find a literal full-report collision across target distances 0 and 1."""
    tape = indexed(tuple(range(1,len(word)+1)),rows)
    for u in range(1<<len(ctrl)):
        x = word | {i:(u>>k)&1 for k,i in enumerate(ctrl)}
        y = encode(x,range(1,len(x)+1))
        if report(y,tape)==report(y^(1<<(ls[0]-1)),tape):
            return
    raise AssertionError("no distance collision")


def report_table(sign,quarter):
    d = list(ring(1)) if quarter else [(i,(i+1)%4) for i in range(4)]
    rows = print_case(d,quarter,sign)
    q,inc,word = read(rows)
    assert word==direct(rows,sign)
    ls = list(inc)
    factors = transport(q,inc)
    if not quarter:
        assert len(factors)==len(ls)==4 and set(factors.values())=={HALF}
        wanted = [(i[0],l) for (i,l) in factors]
        clauses = [c for c in rows if any(a in c and any(abs(x)==l for x in c)
                                           for a,l in wanted)]
        assert len(clauses)==8
    else:
        assert len(q)==5 and len(ls)==2 and all(set(ns)==set(q) for ns in inc.values())
        positive = [i for i in q if all(false(t,word) for t in i)]
        negative, = set(q)-set(positive)
        assert len(positive)==4
        clauses = []
        for i in positive+[negative]:
            for l in ls:
                c, = [c for c in rows if set(i)<=set(c) and l in map(abs,c)]
                assert (l in c)==(bool(word[l])^(i==negative))
                clauses.append(c)
    ctrl = sorted(set(abs(t) for c in clauses for t in c)-set(ls))
    same_full_report(rows,word,ls,ctrl)
    local = indexed(ls+ctrl,clauses)
    dim = 2**len(ls)
    w = encode(word,ls)
    phase,coeff = {}, []
    for u in range(2**len(ctrl)):
        x = {v:(u>>k)&1 for k,v in enumerate(ctrl)}
        if quarter:
            p = sum(int(all(false(t,x) for t in i))<<j for j,i in enumerate(positive))
            n = all(false(t,x) for t in negative)
            k = (1 if p in (1,2,3) else 2 if p in (4,8,5) else 4 if p in (7,15)
                 else 0 if (p,n) in ((0,0),(6,1)) else 3)
        else:
            k = sum(int(false(a,x))<<ls.index(l) for a,l in wanted)
        values = []
        for y in range(dim):
            mask = report(u*dim+y,local)
            if quarter:
                v = term(k,y^w) if k!=4 else (-1 if y^w==1 else 1)
            else:
                v = (-1)**mask.bit_count()
                assert v==term(k,y)*((-1)**report(u*dim,local).bit_count())
            # Compile once. At run time only mask is accessible.
            assert phase.setdefault(mask,v)==v
            values.append(phase[mask])
        coeff.append([sum(term(y,s)*values[y] for y in range(dim))
                      for s in range(dim)])
    coeff = np.array(coeff).T
    if quarter:
        assert len(phase)==79
        for row in coeff:
            assert Counter(abs(row))=={0:756,2:16,4:252}
    else:
        assert np.all(np.count_nonzero(coeff,axis=1)==2)
    psi = coeff/(dim * sqrt(2**len(ctrl)))
    p,rate = contract(psi,ls,ctrl,word,rows,sign)
    assert abs(p-1)<1e-11 and abs(rate-1)<1e-11
    print('visible',len(word),len(rows),sign,len(phase),p,rate)

def guarded(groups,sign):
    core = emit(4,sign)
    w, _ = recover(core)
    rows = [c for c in core if all(abs(t) in w for t in c)]
    assert len(rows)==65
    perm = list(w)+list(range(25,25+9*groups))
    perm.remove(1)
    rng = Random(7338+groups)
    rng.shuffle(perm)
    change = {1:1,**{x:rng.choice((-i,i)) for i,x in enumerate(perm,2)}}
    for i in range(groups):
        a,b,*cell = range(25+9*i,25+9*(i+1))
        x,y,z,w1,c,d,l = cell
        rows.extend([(a,b,-j) for j in cell[:-1]])
        rows.extend([(x,y,l),(z,w1,l),(-c,d,-l)])
        for j,k in ((1,-1),(-1,1),(-1,-1)):
            rows.extend([(j*a,k*b,t) for t in (-1,1)])
    rng.shuffle(rows)
    return tuple(tuple(change[abs(t)]*(1 if t>0 else -1) for t in rng.sample(row,3)) for row in rows)


def cell(rows,word,l):
    # Parse canonical signs and addresses using the actual rows.
    target = sorted([c for c in rows if l in map(abs,c)],
                    key=lambda c:(l in c)!=bool(word[l]))
    assert [(l in c)==bool(word[l]) for c in target]==[True,True,False]
    raw = [abs(t) for c in target for t in c if abs(t)!=l]
    assert len(set(raw))==6
    links = [next(c for c in rows if c not in target and v in map(abs,c)) for v in raw]
    guards = sorted(set(map(abs,links[0]))-{raw[0]})
    assert len(guards)==2
    for v,c in zip(raw,links,strict=True):
        assert set(map(abs,c))=={v,*guards} and (v in c)==bool(word[v])
    monitor = [c for c in rows if set(map(abs,c))=={1,*guards}]
    assert len(monitor)==6
    rest = raw+guards
    same_full_report(rows,word,[l],raw)
    chosen = monitor+links+target
    local = indexed([l]+rest+[1],chosen)
    assert len(chosen)==sum(any(abs(t) in rest+[l] for t in c) for c in rows)
    on = [tuple(int(t<0) for t in c if abs(t)!=l) for c in target]

    def scalar(mask):
        """No raw input to the phase."""
        flags = mask>>12
        assert not (flags&3 and flags&4)
        if mask&63:
            return G if flags&3 else J if flags&4 else 1
        value = ((mask>>6)&63)^encode(word,raw)
        for j,(a,b) in enumerate(on):
            if value>>(2*j)&3 == a+2*b:
                return (-1)**(((flags>>j)&1) ^ int(j==2))
        return 1

    psi = np.empty((2,256),dtype=complex)
    seen = {}
    for u in range(256):
        for pin in range(2):
            f = []
            for bit in range(2):
                mask = report(bit|(u<<1)|(pin<<9),local)
                assert bool(mask&63)==(u>>6!=encode(word,guards))
                if not mask&63:
                    assert (mask>>6)&63 == (u&63)^encode(word,raw)
                phase = scalar(mask)
                assert seen.setdefault(mask,phase)==phase and abs(abs(phase)-1)<1e-13
                f.append(phase)
            pair = (H @ f)/sqrt(512)
            if pin==0:
                psi[:,u] = pair
            else:
                assert np.max(abs(pair-psi[:,u]))==0
    assert abs(np.vdot(psi[1],psi[1])-float(P))<1e-12
    # The same three independent quarter controls with access to raw bits.
    factors = transport({i:THREE for i in range(3)}, {l:{0,1,2}})
    assert factors and F(37,64)>HALF
    return rest,psi,len(seen)


def gram():
    # Report labels: empty, first, second, both, opposite.
    m = np.zeros((5,5),dtype=int)
    for x in range(64):
        p = int(x&3==0)+2*int(x>>2&3==0)
        n = 4*int(x>>4==0)
        e = np.eye(5,dtype=int)[p]-np.eye(5,dtype=int)[n]
        m += 3*np.outer(e,e)
    d = np.diag([171,57,57,19,57])
    minus = m.copy()
    for a,b,c in ((1,2,9),(1,3,3),(2,3,3)):
        e = np.eye(5,dtype=int)[a]-np.eye(5,dtype=int)[b]
        m += c*np.outer(e,e)
    goal = np.array([9,3,3,1,3])
    assert np.array_equal(d-m,np.outer(goal,goal))
    assert abs(goal @ [1,G,G,G,J])<1e-12
    # Independently recover the real-sign maximum from all local branches.
    vals = []
    for f in product((-1,1),repeat=5):
        vals.append(sum(3*(f[int(x&3==0)+2*int(x>>2&3==0)]-f[4*int(x>>4==0)])**2
                        for x in range(64)))
    assert max(vals)==360 and np.trace(d)==361
    assert max(round(np.vdot(f,minus @ f).real) for f in
               product((1,-1,1j,-1j),repeat=5))==360
    # Two hidden cells and non-product vector assignments to the 25 labels.
    a = np.diag([84,12,12,4,16])*6
    assert np.trace(a)==768
    for factor in (1,3,19):
        k = np.kron(a+factor*minus,a+factor*minus)
        bound = (768+factor*361)**2
        f = np.kron([1,G,G,G,J],[1,G,G,G,J])
        assert abs(np.vdot(f,k @ f).real-bound)<1e-6
        for seed in range(10):
            rng = np.random.default_rng(seed)
            work = rng.normal(size=(25,3))+1j*rng.normal(size=(25,3))
            work /= np.linalg.norm(work,axis=1,keepdims=True)
            assert np.vdot(work,k @ work).real <= bound
    assert F(3,4)*F(361,768)+F(1,4)*F(37,64)==P
    print("hidden signed/complex",max(vals),np.trace(d),"out of 768")


def blocked(groups,sign):
    rows = guarded(groups,sign)
    word = direct(rows,sign)
    ls = sorted(i for i,c in Counter(abs(t) for row in rows for t in row).items() if c==3)
    assert len(ls)==groups
    covered = set()
    rate = 1.
    for l in ls:
        rest,psi,seen = cell(rows,word,l)
        assert not covered.intersection(rest)
        covered.update(rest)
        p,_ = contract(psi,[l],rest,word,rows,sign)
        assert abs(p-(.5+sqrt(float(P*(1-P)))))<1e-12
        rate *= p
    # Join the local positive amplitudes, check every actual word and reflect.
    amps = np.array([sqrt(rate)**(1/groups),sqrt(1-rate**(1/groups))])
    out = np.ones(1)
    for l in ls:
        out = np.kron(amps[::1-2*word[l]],out)
    valid = []
    for t in range(len(out)):
        trial = word | {l:(t>>k)&1 for k,l in enumerate(ls)}
        valid.append(all(any(not false(j,trial) for j in c) for c in rows))
    assert sum(valid)==1 and abs(sum(out[np.array(valid)]**2)-rate)<1e-12
    joint = clock(out,np.array(valid),4)
    assert clock(out,np.array(valid)&(word[1]!=sign),4)==0
    print("guarded",len(word),len(rows),sign,seen,rate,joint)


if __name__=='__main__':
    hogg()
    gram()
    for sign in (0,1):
        for quarter in (False,True):
            report_table(sign,quarter)
        for size in (1,2):
            blocked(size,sign)
    rho = .5+sqrt(float(P*(1-P)))
    print("analytic",rho,rho**1000000)
