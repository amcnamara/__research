"""The 39-colour comparison after reading the entire scrambled active support."""
from hashlib import sha256
from random import Random

import numpy as np

from one_false_majority_literal_on_the_signed_matching_rows import (
    SOCKETS, cap, hostile_colour, printed_rows, transformed, read, literal_score,
)
from dependent_parity_squares_around_one_clause import lifted
from one_paid_selector_still_requires_an_original_witness import charge
from check_dependent_parity_squares_on_mixed_quadratic_rows import size
from unpacking_the_false_matching_pin_from_three_site_components import (
    accepted,apply,unpack,
)


def print_support(old,marker,seed):
    r = max(abs(x) for c in old for x in c)
    ports,clauses = charge(r,[[(abs(j)-1,int(j<0)) for j in row] for row in old])
    n = 2+3*ports+3*len(clauses)
    target = 4+2*(abs(marker)-1)
    # Port zero is on when the original signed variable is off.
    target *= 1 if marker>0 else -1
    if n<1000:
        trial,H,_ = lifted(ports,clauses)
        assert n==trial
    first = 3+3*ports
    Q = np.array(clauses,dtype=np.int32)
    del clauses
    h = (Q[:,:,0]+3)*(2*Q[:,:,1]-1)
    x = Q[:,:,0]+3+(Q[:,:,1]+1)*ports
    z = np.arange(first,n+1,3,dtype=np.int32)
    y = np.column_stack((z,z+1,z))
    a = np.column_stack((z+2,-z-2,z+1))
    rows = np.empty((len(Q),3,8,3),dtype=np.int32)
    for b,(t,l,r) in enumerate([(x,y,a),(h,y,a),(y,x,h),(a,x,h)]):
        rows[:,:,2*b] = np.stack((t,l,-r),axis=-1)
        rows[:,:,2*b+1] = np.stack((t,-l,r),axis=-1)
    rows = rows.reshape(-1,3)
    if n<1000:
        assert sorted((sum(1 << (abs(int(i))-1) for i in c),
                       sum(1 << (int(i)-1) for i in c if i>0)) for c in rows)==sorted(H)
    rng = np.random.default_rng(seed)
    names = np.arange(n+1,dtype=np.int32)
    rng.shuffle(names[1:])
    names *= rng.choice([-1,1],len(names))
    table = apply(names,rows)
    rng.shuffle(table)
    rng.permuted(table,axis=1,out=table)
    return n,table,int(apply(names,target))


def forced(rows,request,known):
    pins = dict(known)
    while abs(request) not in pins:
        before = len(pins)
        for clause in rows:
            if any(pins.get(abs(i))==int(i>0) for i in clause):
                continue
            left = [i for i in clause if abs(i) not in pins]
            assert left
            if len(left)==1:
                j, = left
                pins[abs(j)] = int(j>0)
        assert len(pins)>before
    return pins[abs(request)]!=int(request>0)


def check(n,table,request):
    print("positions",n,"ambient",size(n),"corners",len(table),
          "sha",sha256(table.astype("<i4",copy=False)).hexdigest(),request,flush=True)
    obs = unpack(n,table,request)
    model,choices,pieces = read(obs.clauses)
    assert len(choices)==12 and len(pieces)==117
    for selected in choices:
        word = model.old_word(selected,pay=False)
        assert literal_score(obs.clauses,word)==0
        rare = {}
        for core,(flag,polarity) in zip(model.source.cores,model.local):
            k = flag.bit_length()-1
            j = core.sites[k]
            rare[j]=word[j]
            legal = [x for x in core.legal if (x>>k)&1==word[j]]
            assert legal
            if len(legal)==1:
                for h,site in enumerate(core.sites):
                    rare[site]=legal[0]>>h&1
        assert forced(obs.clauses,obs.request,rare)
        bits = obs.fill(word)
        assert bits[abs(request)]!=int(request>0)
        assert accepted(table,bits)
    print("read",len(obs.clauses),"request",obs.request,"forced",len(choices),
          "last lift",sha256(bits[1:]).hexdigest(),flush=True)


def run(g=8):
    for seed in range(12):
        trial = print_support([(1,2,3),(-2,3,-1)],2,seed)
        obs = unpack(*trial)
        assert len(obs.clauses)==2
        good = 0
        for w in range(8):
            word = {i+1:w>>i&1 for i in range(3)}
            ok = literal_score(obs.clauses,word)==0
            if ok:
                good += 1
                assert accepted(trial[1],obs.fill(word))
        assert good==6
    T,_ = hostile_colour(*cap(SOCKETS[g]))
    plain = printed_rows(len(T)//3,T)
    for seed,desired in [(37,1),(38,-1)]:
        rows,sign = transformed(plain,Random(seed))
        if sign[5]*desired<0:
            rows = tuple(tuple(-x if abs(x)==abs(sign[5]) else x for x in c) for c in rows)
            sign[5] *= -1
        check(*print_support(rows,sign[5],397001+seed))


if __name__=="__main__":
    run()
