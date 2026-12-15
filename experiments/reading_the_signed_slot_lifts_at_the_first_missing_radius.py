"""Primary and full signed words for the pinned neutral-spare controls."""
from itertools import product
from math import comb
from functools import reduce
from operator import xor

from checking_every_gate_on_the_exclusive_choice_pin import inverse
from mixing_the_slot_primaries_through_a_frozen_hub import change,fixture as compact
from nonrooted_choices_on_faces_and_cubic_graphs import rows
from testing_public_signed_triples_without_a_complete_border import encode
from two_families_of_odd_demands_on_the_same_slots import fixture,offered
from spanning_the_signed_slot_words_by_moving_five_spares import (
    cover,pivots,moves,input_groups,patterns,answers)


def complete(s,pin,sign,t=3,extra=False):
    M,d,c = offered(t,extra,s,True)
    n,F = rows(M+[[0,c]],d)
    F.append({1<<(n-1),*([0] if pin else [])})
    m,w = len(M),s+4
    assert n==m*w+1
    b = 1
    while 3**b<n:
        b += 1
    A = [(3,)*b]+[tuple((a if i==j else 3) for i in range(b))
                  for j in range(b) for a in [1,2]]
    used = set(A)
    for v in product((1,2,3),repeat=b):
        if len(A)==n:
            break
        if v not in used:
            A.append(v)
    assert len(A)==n and len(set(A))==n
    # Distinct nonzero two-bit symbols have determinant one.
    Y = [0]*n
    index = [w*j+i for j in range(m) for i in range(0,w-3,2)]
    for r in range(b):
        for k in [0,1]:
            Y[index[r]+k] = sum(2<<i for i,v in enumerate(A) if v[r]>>k&1)
    # Differences from the all-threes column give the 2b unit directions.
    # Choose a basis of unit rows greedily to complete the transform.
    B = {}
    def add(v):
        while v:
            j = v.bit_length()
            if j not in B:
                B[j] = v
                return True
            v ^= B[j]
        return False
    assert all(add(v) for v in Y if v)
    D = [i for i in range(n) if not Y[i]]
    for i in range(n):
        if add(2<<i):
            Y[D.pop()] = 2<<i
    assert not D
    L = [u^(Y[j+1] if (j+1)%w else 0)
         for j,u in enumerate(Y[:-1])] + [Y[-1]]
    inverse(L)
    H = change(F,L)
    guards = [(w-1)*j+w-2 for j in range(7)]
    donor = reduce(xor,(H[j] for j in guards))
    H[guards[0]] = donor
    for f in H:
        if sum(x.bit_count()==2 for x in f)<4:
            f ^= donor
    assert len({v for f in H for v in f if v.bit_count()==2})==comb(n,2)
    C,_,P = encode(n,H,sign,14,preserve=True,with_primary=True)
    return C,P,L


def profile(C,all_radius=5):
    data,cols,keys,stats = cover(C,all_radius)
    if not data:
        print('empty',len(C),flush=True)
        return None
    assert len(data)==stats['patterns']*sum(1 for _ in moves(stats['spares'],all_radius))
    _,gates = input_groups(C)
    print('live',len(C),len(cols),len(keys),len(gates),len(data),stats,flush=True)
    profiles = []
    for fixed in (True,False):
        mask = sum(1<<i for i,(_,b,_) in enumerate(data) if not fixed or not b)
        for names in [keys,keys+gates]:
            B = list(pivots(cols,names,len(data),mask))
            ranks = [sum(data[j][0]<=k for j,_,_ in B)
                     for k in [0,2,3,4,5,6]]
            j,f,o = B[-1]
            if not fixed and j:
                assert answers(len(data),cols,f,o)=={0:0,1:j}
            print('ranks',fixed,len(names),ranks,j,len(f),o,flush=True)
            profiles.append(ranks)
    return profiles

def menus():
    # Recover the blank positions on both pin trials. Use the printed
    # order only to prepare a permuted, translated input to the reader.
    for t,s in [(4,5),(6,8),(9,10)]:
        for extra,pin in product((0,1),repeat=2):
            M,d,c = offered(t,bool(extra),s,True)
            M = list(reversed(M))
            shifts = [17*i+5 for i in range(len(M))]
            V = [{a^z for a in U} for z,U in zip(shifts,M)]
            stats = {}
            pairs,J = patterns(V,reduce(xor,shifts,d^c*pin),stats)
            assert len(pairs)==pin*t*(8>>extra)
            if pin:
                assert len(J)==s
                assert {p.count(None) for p,z in pairs}=={s}
                print('translated',t,s,extra,pin,stats,flush=True)


def printed():
    for sign in [0,1]:
        for pin in [0,1]:
            C = compact(s=6,pin=pin,sign=sign,kind='suffix')[3]
            R = profile(C,6)
            if pin:
                assert R == [[1,16,26,26,26,26],[1,16,45,50,50,50],
                             [9,38,44,44,44,44],[12,51,85,86,86,86]]
            else:
                assert R is None
        for pin in [0,1]:
            C,_,_ = complete(5,pin,sign)
            R = profile(C)
            if pin:
                assert R == [[1,11,17,17,17,17],[1,11,31,71,78,78],
                             [9,30,33,33,33,33],[24,147,228,317,319,319]]
            else:
                assert R is None
        for pin in [0,1]:
            C = fixture(3,pin,sign,s=4,neutral=True)[3]
            R = profile(C)
            assert bool(R)==bool(pin)
            if pin:
                assert R == [[1,7,10,10,10,10],[1,7,15,23,23,23],
                             [9,21,24,24,24,24],[24,96,136,156,156,156]]


if __name__=='__main__':
    menus()
    printed()
