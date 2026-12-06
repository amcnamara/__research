"""Independent full-gate, exact Born, buffered conditional and numbered-word controls."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from random import Random
from struct import pack

import numpy as np

from amplifying_a_reversible_program_on_buffered_named_sat_fibers import (
    CircuitDevice, DyadicFilter, GaussianPreparation, choose_outcome, draw_at_frame,
    marker_gates, native_sample, ordinary_reference, outcome_weights, trial_gates,
)
from canceling_unobserved_star_components_in_activity_polynomials import fundamental
from check_private_frames_and_last_cell_native_passage import socket_fixture
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL, HardEquations
from included_rows_at_one_common_sat_temperature import grid_weight
from two_fixed_quantum_programs_on_named_sat_site_neighborhoods import BufferedSitePrograms, binomial_imbalance_cap


def preparation(a,b,twist=False):
    # The input-zero column is a|00>+ib|11>; the remaining columns belong to U as well.
    real = [[a,b,0,0],[0,0,a,b],[0,0,0,0],[0,0,0,0]]
    imag = [[0,0,0,0],[0,0,0,0],[0,0,b,-a],[b,-a,0,0]]
    if twist:
        # Same hot label and input-zero state, with a different inverse on other inputs.
        real = [[row[i] for i in (0,2,3,1)] for row in real]
        imag = [[row[i] for i in (0,2,3,1)] for row in imag]
    return GaussianPreparation(real,imag,1), (real,imag),F(b*b,a*a+b*b)


def normed(weights):
    total = sum(map(sum,weights))
    return tuple(tuple(F(n,total) for n in row) for row in weights)


def sparse_execution(matrix, wires, gates, flag, label):
    """Execute literal Hadamards, classical reversible gates, Z, U and its adjoint."""
    matrices = tuple(np.asarray(a,dtype=object) for a in matrix)
    n = len(matrices[0])
    state = {0:(1,0)}
    gate_count = Counter()
    for name,target,controls in gates:
        gate_count[name]+=1
        new = {}
        def add(pos,re,im):
            assert pos.bit_length()<=wires
            u,v = new.get(pos,(0,0))
            new[pos] = (u+re,v+im)
        if name.startswith('U'):
            a,b = matrices if name=='U' else (matrices[0].T,-matrices[1].T)
            for pos,(re,im) in state.items():
                j = pos % n
                for i in range(n):
                    if a[i,j] or b[i,j]:
                        add(pos-j+i,a[i,j]*re-b[i,j]*im,b[i,j]*re+a[i,j]*im)
        else:
            for pos,(re,im) in state.items():
                active = all((pos>>i)&1==v for i,v in controls)
                if not active:
                    add(pos,re,im)
                elif name=='H':
                    zero = pos & ~(1<<target)
                    sign = 1-2*((pos>>target)&1)
                    add(zero,re,im)
                    add(zero|(1<<target),sign*re,sign*im)
                elif name=='Z':
                    sign = 1-2*((pos>>target)&1)
                    add(pos,sign*re,sign*im)
                elif name=='X':
                    add(pos^(1<<target),re,im)
                else:
                    raise AssertionError(name)
        state = {key:value for key,value in new.items() if value!=(0,0)}
    out = [[0,0],[0,0]]
    for pos,(re,im) in state.items():
        assert pos>>(flag+1)==0, 'work qubit remained entangled'
        out[(pos>>flag)&1][(pos>>label)&1] += re*re+im*im
    return out,gate_count


def exact_gate_controls():
    tests = gates = bad = analytic = 0
    for a,b in ((1,0),(0,1),(1,1),(4,3),(15,2)):
        for twist in (False,True):
            oracle,matrix,x = preparation(a,b,twist)
            for w,s in product((F(1,2),F(3,4),F(5,8)),(-2,-1,0,1,2)):
                test = DyadicFilter.for_frame(w,s)
                good = [(1-x)*(1 if s<=0 else w**s), x*(1 if s>=0 else w**(-s))]
                p = sum(good)
                last,current = F(-1),F(1)
                for k in range(5):
                    got = normed(outcome_weights(oracle,test,k))
                    assert got[1] == tuple(v*current**2 for v in good)
                    last,current = current,2*(1-2*p)*current-last
                    analytic+=1
                    if test.tag_bits<=4 and k<3:
                        flag = 2+test.tag_bits
                        out,counts = sparse_execution(matrix,2*flag+1,trial_gates(test,2,1,k),flag,1)
                        assert normed(out)==got and (counts['U'],counts['Udag'])==(k+1,k)
                        gates += sum(counts.values())
                        tests += 1
                    if k==1 and x not in (0,1):
                        wrong = normed(outcome_weights(oracle,test,k,forget_garbage=True))
                        if wrong[1][1]*sum(got[1])!=got[1][1]*sum(wrong[1]):
                            bad += 1
    assert bad>0
    return tests,gates,analytic,bad


def measured_device_control():
    # The sampler only submits gate sequences. This backend resets, executes and measures.
    _,matrix,_=preparation(8,1,True)
    calls=Counter()
    def submit(wires,gates,flag,label,rng):
        weights,counts=sparse_execution(matrix,wires,gates,flag,label)
        calls.update(counts)
        return choose_outcome(weights,rng)
    device=CircuitDevice(2,1,submit)
    f=BufferedSitePrograms(((3,0),(5,1),(8,0)),4,1)
    rng=Random(300)
    totals=Counter()
    for frame in (0,2,7,8,13,3,2,2,2,2):
        y,receipt=draw_at_frame(f,frame,F(1,4),device,ordinary_reference,rng)
        assert (y^frame)&f.pinned in (0,f.centers)
        totals['U']+=receipt.forward
        totals['Udag']+=receipt.inverse
    assert (totals['U'],totals['Udag'])==(calls['U'],calls['Udag'])
    assert calls['Udag']>0
    return calls['U'],calls['Udag']


def comparator_controls():
    tests=0
    rng=Random(7602)
    weight=grid_weight(COLD_CELL)
    assert weight==F(524643,1<<27)
    for s in (-125,-29,-2,-1,0,1,3,124):
        test=DyadicFilter.for_frame(weight,s)
        moves=marker_gates(test,2,1)
        samples={0,(1<<test.tag_bits)-1,test.threshold-1,test.threshold}
        samples.update(rng.getrandbits(test.tag_bits) for _ in range(3))
        for tag in sorted(r for r in samples if 0<=r<1<<test.tag_bits):
            for label,flag in product((0,1),repeat=2):
                flag_wire=2+test.tag_bits
                original=(tag<<2)|(label<<1)|(flag<<flag_wire)|1
                state=original
                for name,target,controls in moves:
                    assert name=='X'
                    if all((state>>i)&1==v for i,v in controls):
                        state ^= 1<<target
                assert (state^original)==(int(test.accepts(label,tag))<<flag_wire)
                tests+=1
        bound=test.window
        n,d=(4<<test.tag_bits),test.threshold
        assert (bound-1)**2*d<n<=bound**2*d
    return tests


def all_frame_laws():
    # Six named sites. Compute the normalized finite hot law first, then erase g.
    records=((3,0),(6,1),(24,1),(40,0),(48,1))
    f=BufferedSitePrograms(records,6,2)
    rows=len(f.changed)
    exact=truncated=0
    for a,b,w in product((0,1,3),(1,2),(F(3,4),grid_weight(COLD_CELL))):
        oracle,_,x=preparation(a,b)
        for eps in (F(0),F(1,8)):
            aggregate=[F(0)]*64
            desired=[F(0)]*64
            joint_tv=F(0)
            cap=binomial_imbalance_cap(rows,eps)
            for g in range(64):
                s=f.imbalance(g)
                full=[(1-x if (g^y)&f.pinned==0 else x if (g^y)&f.pinned==f.centers else 0)
                      *w**sum(((r&y).bit_count()%2)^h for r,h in records) for y in range(64)]
                z=sum(full)
                if abs(s)>cap:
                    label=(x+int(s>0))/2
                else:
                    options=outcome_weights(oracle,DyadicFilter.for_frame(w,s),0 if g%3==0 else g%4)
                    if not sum(options[1]):
                        options=outcome_weights(oracle,DyadicFilter.for_frame(w,s),0)
                    label=F(options[1][1],sum(options[1]))
                base=[y for y in range(64) if not (g^y)&f.pinned]
                masses=[w**sum(((r&y).bit_count()%2)^h for r,h in records) for y in base]
                den=sum(masses)
                simulated=[F(0)]*64
                for y,v in zip(base,masses,strict=True):
                    simulated[y]+=v/den*(1-label)
                    simulated[y^f.centers]+=v/den*label
                for y in range(64):
                    actual=full[y]/z
                    aggregate[y]+=simulated[y]/64
                    desired[y]+=actual/64
                    joint_tv+=abs(simulated[y]-actual)/128
                    if eps:
                        truncated+=1
                    else:
                        exact+=1
            tv=sum(abs(p-q) for p,q in zip(aggregate,desired,strict=True))/2
            assert tv<=joint_tv<=eps
    return rows,exact,truncated


def reference_control(fibers,frame,w,rng):
    first=ordinary_reference(fibers,frame,w,rng)
    assert (first^frame)&fibers.pinned==0
    return first


def checksum(printer):
    dig=sha256()
    for row in printer:
        dig.update(pack('<iii',*row))
    return dig.hexdigest()


def literal_loss(printer,named,expected_names):
    assert named.keys()==expected_names and set(named.values())<={0,1}
    return sum(not any(bool(named[abs(v)])==(v>0) for v in row) for row in printer)


def physical(decorated):
    native,keep=socket_fixture(decorated,Random(291770+decorated),copies=64)
    digest=checksum(native.printed)
    assert digest==('75cb573b0a445ab7355c0ba8d9d029885da5a0b8efa8b48c33d984af34969127',
                    '845cad268e1f4dd7907385a99937c3529cfeaf28af457f2fd5a760ed1ec04f2b')[decorated]
    rec=native.restriction(keep,flipped=1<<3)
    f=BufferedSitePrograms(rec,len(native.sites),2)
    j=len(f.changed)
    selected=[rec[i] for i in f.changed]
    _,deps=fundamental([r for r,_ in selected])
    assert not deps and (len(rec),j,f.sites-f.pinned.bit_count())==(250,124+decorated,2)
    assert [i for i,(clean,noise) in enumerate(zip(native.restriction(keep),rec,strict=True)) if clean!=noise]==[3]
    w=grid_weight(COLD_CELL)
    names={abs(v) for row in native.printed for v in row}
    s=2-decorated
    oracle,_,x=preparation(16**s,1)
    rng=Random(473661+decorated)
    outputs=[]
    calls=0
    checks=0
    for target in (s,-s,s):
        bad=(j+target)//2
        flags=sum(1<<i for i in rng.sample(range(j),bad))
        g=HardEquations([(r,h^((flags>>i)&1)) for i,(r,h) in enumerate(selected)],
                        f.sites,(1<<j)-1).draw(rng)
        assert f.imbalance(g)==target
        state,trace=draw_at_frame(f,g,w,oracle,reference_control,rng)
        second=bool((g^state)&f.pinned)
        assert (g^state)&f.pinned==(f.centers if second else 0)
        # Fixed-frame check of every atom of both fibers by independent native row weights.
        free=[i for i in range(f.sites) if not (f.pinned>>i)&1]
        masses={}
        for mask,side in product(range(1<<len(free)),(0,1)):
            y=(g&f.pinned)^sum(((mask>>i)&1)<<pos for i,pos in enumerate(free))^(f.centers if side else 0)
            errors=sum(((r&y).bit_count()%2)^sign for r,sign in rec)
            masses[mask,side]=(x if side else 1-x)*w**errors
        ideal=x*w**(-target)/(1-x+x*w**(-target))
        measured=outcome_weights(oracle,DyadicFilter.for_frame(w,target),trace.iterations[-1])
        assert F(measured[1][1],sum(measured[1]))==ideal
        assert all(masses[m,1]*(1-ideal)==masses[m,0]*ideal for m in range(1<<len(free)))
        checks+=len(masses)
        loss,word=native.complete(state)
        assert loss==literal_loss(native.printed,word,names)
        outputs.append((target,int(second),loss,trace.forward,trace.inverse,len(trace.iterations)))
        calls+=trace.forward+trace.inverse
    assert any(o[4]>0 for o in outputs)
    # These are unconditional frame-averaged samples, with no witness postselection.
    ordinary,_,_=preparation(3,4,True)
    public=[]
    for eps in (F(0),F(1,100),F(1,8)):
        loss,word=native_sample(native,keep,1<<3,2,ordinary,rng,epsilon=eps)
        assert loss==literal_loss(native.printed,word,names)
        public.append(loss)
    print('Native',bool(decorated),'SHA256',digest,'named sites/changed/free',f.sites,j,2,
          'signed controlled-frame trials (S, label, loss, U, inverse, attempts)',outputs,
          'erased-frame losses',public,'cutoff 720','reference atoms',checks,'measured calls',calls,
          'full literal scores',len(native.printed)*(len(public)+len(outputs)),flush=True)


if __name__=='__main__':
    print('Expanded trial circuits, primitive gates, exact Grover observations, wrong-garbage changes',
          *exact_gate_controls(),flush=True)
    print('Measured device forward/inverse calls',*measured_device_control(),flush=True)
    print('Reversible comparator-register endpoints',comparator_controls(),flush=True)
    print('Changed rows and exact/TV-budgeted joint frame/word atoms',*all_frame_laws(),flush=True)
    for decor in (False,True):
        physical(decor)
