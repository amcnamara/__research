"""Independent signed-history check using a reversible, delayed table reader.

Each seed acts only through the set of surviving assignments. Group all
seeds with this set by exact counting; do not condition the extractor on it.
One tick here is a table transition, not a bound on generic SAT verification.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import ceil

import numpy as np

from naming_a_multiparty_dnf_term_in_public_clause_activations import public_rows, verify
from one_activation_body_for_all_hashes_and_parity_masks import HashBody

MASKS = 1024
WITNESSES = (1,2,4)
BOUND = 4096
DURATION = 74000
LATE = 49


def code(x):
    # Discrete log table of X modulo X^3+X+1.
    cycle = (1,2,4,3,6,7,5)
    if x == 0:
        return 1
    return 1+sum(cycle[d*cycle.index(x)%7] << (1+3*j) for j,d in enumerate([1,3,5]))


def odd_table():
    table = {}
    for k in (1,3):
        for labels in combinations(range(8),k):
            a = 0
            for x in labels:
                a ^= code(x)
            assert a not in table
            table[a] = labels
    return table


def rows(truth):
    # Direct truth table to signed proper clauses, with no order assumed.
    return [tuple((-1 if x>>j&1 else 1)*(j+1) for j in range(3))
            for x in range(8) if x not in truth]


def accepts(cnf,x):
    return all(any((x>>(abs(y)-1)&1)==(y>0) for y in row) for row in cnf)


def step(bucket, row):
    return tuple(x for x in bucket if not ((row & (1+2*x)).bit_count()%2))


def counts(words):
    widths = Counter(0 if v<4 else u for u in range(8) for v in range(8))
    law = Counter()
    partial = Counter({words:1})
    for m in range(8):
        nxt = Counter()
        for bucket,multiplicity in partial.items():
            law[bucket] += multiplicity * widths[m] * (16**(7-m))
            for row in range(16):
                nxt[step(bucket,row)] += multiplicity
        partial = nxt
    assert sum(law.values())==2**34
    return {u:F(v,2**34) for u,v in law.items()}


def signs(n):
    # Ordinary signed dot-product matrix. Apply the full matrix by a
    # dense integer product, without a fast transform.
    return np.array([1-2*(x.bit_count()%2) for x in range(n)],dtype=np.int64)[
        np.arange(n)[:,None] & np.arange(n)[None,:]]


def table(bucket, attack, H):
    # Rows indexed by (mask, polarity). Return raw bits and simulated time.
    z = np.array([0,1])
    truth = np.array([(H[code(x),:,None]<0)^z for x in bucket])
    if not bucket:
        # Try to return a decodable word on a dead history.
        answer = (H[code(1),:,None]<0)^z
        time = np.full_like(answer,DURATION+1 if not attack else 1)
        return answer,time,np.zeros_like(time)
    forced = (truth==truth[0]).all(axis=0)
    target = np.where(forced,1-2*truth[0],0)
    time = np.ones_like(target)
    if len(bucket)==1:
        answer = truth[0]^1  # wrong on every isolated bucket
    elif len(bucket)==2:
        answer = np.ones_like(target)
    else:
        answer = truth[0].copy()
        time[forced] = 8
        # Delay 49 of 512 forced triples. Switch which polarity suffers.
        indices = np.flatnonzero(forced[:,int(attack)])
        time[indices[:LATE],int(attack)] = DURATION+1
    # Corrupt flexible entries. Cap+1 also represents an unbounded wait
    # with the same prefix on flexible and dead histories in case zero.
    if attack:
        answer[~forced] = 1-truth[0][~forced]
    else:
        time[~forced] = DURATION+1
    return answer,time,target


def phase(answer, time, cap):
    # Every input label has two z paths and two fair coin r paths, in
    # that order. Keep a clock, a flag and mask-dependent junk.
    h,z,r = np.indices((MASKS,2,2))
    work = np.zeros((5,MASKS,2,2),dtype=np.int64)
    tick,garbage,flag,out,hist = work
    stop = np.minimum(time[:,:,None],cap)
    def run(backwards):
        if not backwards:
            tick[:] = (tick+stop)%(1<<17)
            hist[:] ^= ((h+1)*4+z*2+r)
            flag[:] ^= (time[:,:,None]>cap)
            garbage[:] ^= ((tick+hist*11)%127)+1
        out[:] ^= np.where(flag,r,answer[:,:,None])
        if backwards:
            garbage[:] ^= ((tick+hist*11)%127)+1
            flag[:] ^= (time[:,:,None]>cap)
            hist[:] ^= ((h+1)*4+z*2+r)
            tick[:] = (tick-stop)%(1<<17)
    run(False)
    state = 1-2*(out^z)
    assert np.all(hist) and np.all(garbage)  # no clean amplitude if the inverse is omitted
    run(True)
    assert not work.any()
    # Undo r and z by actual two-dimensional Hadamards. Keep all four
    # output channels, with a common denominator 4.
    had = np.array([[1,1],[1,-1]],dtype=np.int64)
    return had @ state @ had, state


def named_trials(p,words,u,answer,time,target):
    # Rebuild one genuine history for the same table class. On triples
    # cross both sides of the clock boundary at the charged polarity.
    row = next(r for r in range(16) if step(words,r)==u)
    trials = {(0,0),(MASKS-1,1)}
    if len(u)==3:
        for late in (True,False):
            m,b = np.argwhere((target!=0) & ((time>DURATION)==late))[0]
            trials.add((int(m),int(b)))
        hit = np.argwhere((target!=0) & (time>DURATION))[-1]
        trials.add(tuple(map(int,hit)))
    for m,z in sorted(trials):
        names = p.history(1,4,(row,0,0,0,0,0,0),m,z)
        live = []
        for b,public in enumerate(public_rows(p,None,names)):
            for x in range(8):
                full = p.complete(names,b,[x])
                valid = verify(p,names,b,public,full)
                assert valid==(x in u and b==(z^((code(x)&m).bit_count()%2)))
                if valid:
                    live.append(b)
        signs = set(live)
        assert int(0 in signs)-int(1 in signs)==target[m,z]
        if len(u)==1:
            assert answer[m,z] not in signs
        if len(u)==3 and len(signs)==1:
            assert answer[m,z] in signs


def audit(words,attack,H,decoder):
    p = HashBody(3,rows(words))
    assert [x for x in range(8) if accepts(p.source,x)]==list(words)
    assert all(p.verified(x)==accepts(p.source,x) for x in range(8))
    for y in range(MASKS):
        assert tuple(p.field.unpack(y,3) or ())==decoder.get(y,())
    ok = [y for y,l in decoder.items() if any(accepts(p.source,x) for x in l)]
    law = counts(words)
    paid = forced = net = original = accepted = forced_accept = dirty = F()
    for u,weight in law.items():
        answer,time,target = table(u,attack,H)
        named_trials(p,words,u,answer,time,target)
        denominator = 2*MASKS
        mass = F(int(abs(target).sum()),denominator)
        forced += weight*mass
        paid += weight*F(int((abs(target)*time).sum()),denominator)
        original += weight*F(int((target*(1-2*answer)).sum()),denominator)
        # Clean amplitudes use the full clock cap and all recorded paths.
        Z,path = phase(answer,time,DURATION)
        spectrum = H @ Z.reshape(MASKS,4)
        scale = 4*MASKS
        assert int((spectrum**2).sum())==scale**2
        # Compare against each separately fixed polarity before recombination.
        fixed = H @ path.sum(axis=2)
        assert np.array_equal(fixed.sum(axis=1),spectrum[:,0])
        assert np.array_equal(fixed[:,0]-fixed[:,1],spectrum[:,2])
        # Decide actual success on the original clauses. Never filter on a seed.
        prob = F(int((spectrum[ok,0]**2).sum()),scale**2)
        accepted += weight*prob
        dirty += weight*F(int((spectrum[:,1:]**2).sum()),scale**2)
        signed = F(int((Z[:,0,0]*target[:,0]).sum()),scale)
        direct = F(int((target[:,:,None]*path*(1-2*np.array([0,1])[None,:,None])).sum()),scale)
        assert signed==direct
        net += weight*signed
        if u:
            # The true support is recovered independently by direct sums.
            hull = [y for y,l in decoder.items() if set(l)<=set(u)]
            assert len(hull)*mass==1
            assert signed==F(int(spectrum[hull,0].sum()),scale*len(hull))
            succ = F(int((spectrum[hull,0]**2).sum()),scale**2)
            assert signed**2<=mass*succ and succ<=prob
            forced_accept += weight*succ
            if len(u)==3:
                assert (abs(target).sum(),abs(target[time>DURATION]).sum())==(512,LATE)
                print("triple",words,attack,"hull",hull,"signed numerators",spectrum[hull,0].tolist())
    if not words:
        assert accepted==forced==0
        print("empty",attack,"dirty",dirty,"verified",accepted)
        return
    delta = original/forced
    assert forced==F(33358591,134217728)
    assert delta==F(7385821,33358591)
    assert paid/forced<=BOUND and ceil(4*BOUND/delta)==DURATION
    assert net/forced>=3*delta/4 and (original-net)/original>F(99,400)
    assert accepted>=forced_accept>=net**2/forced>=forced*delta**2/4
    assert accepted>F(20474,100000)
    print("exact verified",accepted)
    print("clock %.8f retained %.8f saturation %.8f verified %.8f hull %.8f dirty %.8f" %
          (paid/forced,net/forced,4*(original-net)/original,accepted,forced_accept,dirty))


if __name__=="__main__":
    H = signs(MASKS)
    D = odd_table()
    assert D[767]==WITNESSES and D[1]==(0,) and len(D)==64
    for words in (WITNESSES,(0,3,5),()):
        for change in (False,True):
            audit(words,change,H,D)
