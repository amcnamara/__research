"""Two targets, full named failures, one coherent bit versus phases.

Only the actual signed triples and the two target names (1 and 2) are
public.  A separate comparator hands the first map a single raw control.
Every block of the final unitary and its inverse is exercised.
"""
from itertools import permutations, product
from math import sqrt
from random import Random

import numpy as np

from preparing_a_verified_witness_from_the_signed_public_input import H, clock
from retaining_work_on_the_actual_count_of_failed_signed_clauses import failures

BASE = ((3,4,-1),(3,4,-2)) + tuple(
    (3*s,4*t,k) for s,t in ((1,-1),(-1,1),(-1,-1)) for k in (-5,5)
) + ((-5,1,2),)
WALSH = np.kron(H,H)


def rename(row, names):
    return tuple(sorted(names[abs(v)-1]*(1 if v>0 else -1) for v in row))


def emit(sign, size):
    rng = Random(64843+sign+13*size)
    names = (1-2*(sign&1),2-4*(sign>>1)) + tuple(
        i*rng.choice((-1,1)) for i in rng.sample((3,4,5),3))
    return tuple(tuple(rng.sample(rename(row,names),3))
                 for row in rng.sample(BASE[:size],size))


def read(rows):
    assert len(rows) in (8,9)
    index = {tuple(sorted(row)):j for j,row in enumerate(rows)}
    assert len(index)==len(rows)
    for perm in permutations((3,4,5)):
        for orient in product((1,-1),repeat=5):
            names = tuple(x*y for x,y in zip((1,2)+perm,orient))
            model = [rename(row,names) for row in BASE[:len(rows)]]
            if set(model)==set(index):
                return names,tuple(index[row] for row in model)
    raise ValueError("outside signed two-target template")


def unit_phases(mask):
    # Both entries separately have modulus one. Each uses the full report
    # as its only run-time input. The eight-clause control has no bit 8.
    if mask & 252:
        t = 1-2*((mask>>8)&1)
        return t,t
    a,b = 1-2*(mask&1),1-2*((mask>>1)&1)
    return (a+1j*sqrt(2)*b)/sqrt(3),(a+1j*sqrt(2)*a*b)/sqrt(3)


def prepare(rows, names, order, method):
    # Keys retain ALL individual failure positions in their received order.
    table = {}
    state = []
    for x in range(32):
        failed = failures(rows,x)
        mask = sum(1<<i for i,j in enumerate(order) if j in failed)
        p,q = unit_phases(mask)
        if method=="qubit":
            v = np.array([[p,p],[q,-q]],dtype=complex)/sqrt(2)
        else:
            # Only this control may inspect a raw, non-target coordinate.
            c = names[4]
            bit = ((x>>(abs(c)-1))&1)^int(c<0) if method=="raw" else method
            v = (p,q)[bit]*np.eye(2,dtype=complex)
        key = (failed,bit) if method=="raw" else failed
        assert np.array_equal(table.setdefault(key,v),v)
        state.append(v)
    return np.array(state),len(table)


def had(v):
    return np.einsum("bc,acd->abd",WALSH,v.reshape(8,4,2)).reshape(32,2)


def sector_mixer(vec,w,s):
    length = np.linalg.norm(vec)
    g = np.zeros_like(vec)
    g[2*(w//4)] = (-1)**((s&w).bit_count())
    phase = np.vdot(g,vec)
    phase = phase/abs(phase) if abs(phase)>0 else 1.
    identity = np.eye(vec.size)
    if length<1e-13:
        return identity
    v = vec/length+phase*g
    unitary = -phase.conjugate()*(identity-2*np.outer(v,v.conj())/np.vdot(v,v))
    assert np.linalg.norm(unitary@vec-length*g)<1e-12
    return unitary


def attempt(rows,U,w,valid):
    assert U.shape==(32,2,2)
    inv = U.conj().transpose(0,2,1)
    assert np.max(abs(U@inv-np.eye(2)))<1e-12
    start = np.zeros((32,2),dtype=complex)
    start[:,0] = 1/sqrt(32)
    first = had(np.einsum("abc,ac->ab",U,start))
    probs = np.array([np.linalg.norm(first[s::4])**2 for s in range(4)])
    out = np.zeros_like(first)
    blocks = []
    for s in range(4):
        vec = first[s::4].ravel()
        block = sector_mixer(vec,w,s)
        assert np.max(abs(block.conj().T@block-np.eye(16)))<1e-12
        blocks.append(block)
        out[s::4] = (block@vec).reshape(8,2)
    out = had(out)
    unmix = had(out)
    for s,block in enumerate(blocks):
        unmix[s::4] = (block.conj().T@unmix[s::4].ravel()).reshape(8,2)
    assert np.linalg.norm(np.einsum("abc,ac->ab",inv,had(unmix))-start)<1e-12
    assert np.linalg.norm(out[:,1])<1e-12 and np.linalg.norm(out.imag)<1e-12
    good = np.array([not failures(rows,x) for x in range(32)])
    assert np.array_equal(good,valid)
    hit = np.linalg.norm(out[good])**2
    assert abs(hit-sum(np.sqrt(probs))**2/4)<1e-12
    live = clock(out[:,0].real,good,4)
    for bit in (0,1):
        same = ((np.arange(32)^w)&(1<<bit))==0
        assert abs(clock(out[:,0].real,good & same,4)-live)<1e-12
        assert clock(out[:,0].real,good & ~same,4)==0
    return probs,hit,live

def check(size,sign):
    rows = emit(sign,size)
    names,order = read(rows)
    passed = np.array([not failures(rows,x) for x in range(32)])
    answers = np.flatnonzero(passed)
    w = sum(int(name<0)<<(abs(name)-1) for name in names)
    assert len(answers)==10-size and passed[w] and all((x&3)==sign for x in answers)
    masks = [[failures(rows,x) for x in range(j,j+4)] for j in range(0,32,4)]
    full = [set(row) for row in masks if len(set(row))==4]
    assert len(full)==2 and len(full[0]&full[1])==12-size
    assert sorted(len(set(t)) for t in masks)==[1]*3+[size-7]*3+[4]*2
    units = 3*(size-8)
    nums = np.array([16*(6-units)+4*units,4*units,4*units,4*units])*3
    for method in ("qubit",0,1,"raw"):
        U,n = prepare(rows,names,order,method)
        probs,hit,live = attempt(rows,U,w,passed)
        expected = nums.copy()
        expected[1:] += {0:(32,64,0),1:(32,0,64)}.get(method,(32,32,32))
        assert np.max(abs(probs-expected/384))<1e-12
        if method in (0,1):
            assert hit<(94742/100000 if size==9 else .75)
        else:
            opt = (66+2*sqrt(765))/128 if size==9 else .75
            assert abs(hit-opt)<1e-12
            if size==9:
                assert hit>94742/100000+1/3000
        print(size,sign,method,"keys",n,"labels",expected//4,"/96",
              "verified",round(hit,12),"clock4",round(live,12))


def first_test():
    # Seven signed clauses leave only 000. Both targets individually
    # maximally separated can destroy all but one collective sector.
    rows = tuple(tuple(i*t for i,t in enumerate(v,1))
                 for v in product((1,-1),repeat=3) if v!=(1,1,1))
    ids = [failures(rows,x) for x in range(8)]
    assert len(set(ids))==8 and not ids[0]
    for f,want in (((1,-1,-1,1),(0,0,0,1)),((1,1,1,-1),(.25,)*4)):
        table = dict(zip(ids,f*2))
        amps = np.array([table[y] for y in ids]).reshape(2,4)/sqrt(8)
        p = ((amps@WALSH)**2).sum(axis=0)
        assert np.max(abs(p-want))<1e-12
        print("initial",want,"verified",sum(np.sqrt(p))**2/4)


if __name__=="__main__":
    first_test()
    for n,s in product((8,9),range(4)):
        check(n,s)
