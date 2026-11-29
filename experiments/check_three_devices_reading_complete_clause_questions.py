"""Exercise signature-only measurements, mirror channels and two Bell devices on named clauses."""

from collections import Counter
from math import sqrt
from random import Random

import numpy as np

from check_magic_square_rows_in_the_folded_pivot_test import (
    audit_rows, regularize, small_square, square_contexts,
)
from check_recovery_from_disagreeing_clause_tuple_answers import ring
from check_seven_linear_filters_after_three_copy_erasures import noisy_dictator, read_cell_bank
from decoding_old_witnesses_from_short_odd_outer_lists import odd_list_from_worlds
from decoding_erased_three_and_five_label_sat_answers import omitted_rows
from sequentially_reading_the_signatures_of_quantum_clause_lists import (
    coarse_step, read_singleton_line, read_table, representative, signature,
)


def same_question():
    forbidden=(0,0,0)
    rng=Random(63028)
    valid=[y for y in range(512) if all((y>>(3*i))&7 for i in range(3))]
    for _ in range(200):
        labels=tuple(rng.sample(valid,rng.choice((1,3))))
        sig=signature(labels)
        ans=representative(forbidden,sig)
        assert signature(ans)==sig and len(ans) in (1,3) and set(ans)<=set(valid)
    # Exactly three of the twenty-seven observed addresses distinguish these signatures.
    w=4 | (4<<3) | (4<<6)
    a,b=1,1<<3
    diff=signature((w,))^signature((w^a,w^b,w^a^b))
    assert sum(bool((diff>>(8*k))&255) for k in range(27))==3
    return 200,3


def rotations(t):
    c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
    return np.array([[c,s],[-s,c]])


def projection_bounds():
    ghz=np.zeros(8)
    ghz[0]=ghz[-1]=1/sqrt(2)
    eye=np.eye(2)
    rng=Random(7401)
    tests=0
    for _ in range(125):
        v=ghz.copy()
        rho=np.outer(ghz,ghz)
        alpha=0.
        for t in range(9):
            ub=rotations(rng.choice((0,.012,-.025,.062)))
            uc=rotations(rng.choice((0,-.015,.03,.075)))
            mc=[np.kron(np.eye(4),np.outer(row,row)) for row in uc]
            mb=[np.kron(np.kron(eye,np.outer(row,row)),eye) for row in ub]
            agreement=sum(b@c for b,c in zip(mb,mc))
            alpha+=1-ghz@agreement@ghz
            v=agreement@v
            # C writes its measured bit, then B subtracts its pointer into that same fresh register.
            # Tracing the pointer dephases only the agreement/difference bit.
            mismatch=np.eye(8)-agreement
            rho=agreement@rho@agreement + mismatch@rho@mismatch
            assert 2*(1-ghz@v)<=4*alpha+1e-10
            assert np.sum((ghz-v)**2)<=alpha+1e-10
            a_basis=rotations(.035)
            ma=[np.kron(np.outer(row,row),np.eye(4)) for row in a_basis]
            witness=np.eye(8)-sum(a@c for a,c in zip(ma,mc))
            before=ghz@witness@ghz
            after=np.trace(witness@rho)
            assert after <= (sqrt(max(0,before))+2*sqrt(max(0,alpha)))**2+1e-10
            tests+=1
    return tests


def alias_and_word():
    # Only the first cell changes phase. At a constant clause a three-point list can alias a singleton.
    old=ring(2)
    w0={i:int((i-1)%3==0) for i in range(1,7)}
    w1=w0.copy()
    w1[1],w1[2]=0,1
    assert not omitted_rows(old,w0) and not omitted_rows(old,w1)
    def atom(q,w):
        return sum(w[abs(v)]<<(3*j+k) for j,r in enumerate(q) for k,v in enumerate(old[r]))
    def data(q):
        y,z=atom(q,w0),atom(q,w1)
        if q==(5,5,5):
            # The first site is permanently true, so both free bits may be changed.
            alias=(y^2,y^4,y^6)
            assert signature(alias)==signature((y,)) and y==z
            return np.array([[1,1],[1,-1]])/sqrt(2),(signature((y,)),signature(alias))
        return np.eye(2),(signature((y,)),signature((z,)))
    tiny=np.zeros((2,4))
    tiny[0,0]=tiny[1,3]=1/sqrt(2)
    h,sigs=data((5,5,5))
    rng=np.random.default_rng(333)
    sig,after=coarse_step(tiny,h,sigs,rng)
    assert sig==sigs[0] and np.allclose(tiny,after)
    # Resolving the alias instead kills half of the original Z correlation with a reference device.
    _,fine=coarse_step(tiny,h,(0,1),rng)
    wrong=abs(fine[1,0])**2+abs(fine[0,3])**2
    assert abs(wrong-.5)<1e-12
    samples=[]
    for seed in (3,12,29,47):
        rng=np.random.default_rng(seed)
        state=tiny.copy()
        def measure(q):
            nonlocal state
            u,s=data(q)
            sig,state=coarse_step(state,u,s,rng)
            return sig
        word,answers,stats=read_table(old,measure,Random(seed))
        assert len(answers)==1000 and stats[-1]==1000 and not omitted_rows(old,word)
        samples.append(tuple(word.values()))
    assert len(set(samples))==2
    return wrong,samples,noisy_dictator(old,word)


def three_atom_words():
    old=ring(2)
    bank,_=read_cell_bank(old)
    choices=[[(w,w,w) for w in bank],[(bank[i],bank[(i+1)%3],bank[(i+2)%3]) for i in range(3)]]
    results=[]
    for perturb in (False,True):
        rng=np.random.default_rng(41804)
        state=np.zeros((2,4))
        state[0,0]=state[1,3]=1/sqrt(2)
        def measure(q):
            nonlocal state
            sigs=tuple(signature(odd_list_from_worlds(old,ws,q)) for ws in choices)
            angle=.027 if perturb and (sum(q)%2) else 0.
            sig,state=coarse_step(state,rotations(angle),sigs,rng)
            return sig
        word,tab,stats=read_table(old,measure,Random(3001))
        assert all(len(v)==3 for v in tab.values()) and not omitted_rows(old,word)
        assert perturb or stats[-1]==1000
        results.append(stats)
    # For singletons measure only the varying first clause and retain a real old word.
    w=bank[0]
    calls=[]
    def line(q):
        calls.append(q)
        return sum(w[abs(v)]<<j for j,v in enumerate(old[q[0]]))
    x=read_singleton_line(old,line,Random(3001))
    assert x==w and len(calls)==len(old) and len({q[1:] for q in calls})==1
    return results,len(calls)


def bell_source():
    source=small_square(square_contexts())
    regular=regularize(source)
    counts=Counter()
    names=audit_rows(regular,counts)
    assert len(names)==144 and regular.loss()==1
    # Bell consistency and zero failure tensorize over the three named copies.
    return len(regular.rows),regular.loss(),dict(counts)


if __name__=="__main__":
    print("Local signature inversions and the sharp minimum changed addresses",same_question())
    print("Sequential noncommuting equality projectors and disturbed test probabilities",projection_bounds())
    print("Coarse and fine readout, printed coherent trees, marks and concealed scores",alias_and_word())
    print("Genuine three-atom tables and one-dimensional singleton scan",three_atom_words())
    print("Literal two-device perfect quantum control",bell_source())
