"""Recover a prescribed bit with at least 21! orientations of the cells left."""
from math import factorial
from random import Random
from sys import argv

import numpy as np

from check_disconnected_transitivity_on_the_permuted_regular_bit import (
    bridge,components,rows_of,syndrome,cube,ordered,MiniDecoder,read_bit,
    scramble,small_layout,TernaryLift,ExactRegular)
from interpolating_a_prescribed_tensor_at_the_forced_ranks import (
    read,by_positions,fixed_cells,partial_orders)
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import (
    path,Refusal,infer)
from orienting_disconnected_cubic_checks_by_transitive_comparison import (
    propagate,read as bounded)


def options(end):
    _,ker = small_layout()
    rows = [list(range(end+3))]
    for j in range(end+3,64):
        z = [0,1,end,end+1,j]
        if sum((ker>>i)&1 for i in z)%2:
            z = sorted(z+[22])
        rows.append(z)
    return rows


def model(end):
    m,ker = small_layout()
    long = [sum(1<<i for i in s) for s in options(end)]
    short = [1<<i for i in range(end+3) if not (ker>>i&1) and i!=2]
    short += [1|(1<<22)|(1<<i) for i in range(end+3) if (ker>>i&1) and i!=22]
    h = short+long
    piv = {}
    assert len(h)==63
    for row in h:
        assert (row&ker).bit_count()%2==0
        w = row
        while w and w.bit_length() in piv:
            w ^= piv[w.bit_length()]
        assert w
        piv[w.bit_length()] = w
    return ExactRegular(TernaryLift(64,h,m.c.offset,0),m.triples),ker


def supports():
    for end in (41,42):
        m,k = model(end)
        a = [path(s) for s in options(end)]
        names,before,after = next(partial_orders(a,set(range(64))))
        assert fixed_cells(names,before,after)=={i:i for i in range(2,end+1)}
        for i in range(end+1,64):
            assert before[i]==(1<<(end+1))-1 and not after[i]
        for old in (infer,propagate):
            try:
                old(a,set(range(64)))
            except Refusal:
                pass
            else:
                raise AssertionError("bounded order reader should decline")
        rng = Random(end)
        labels = list(range(64))
        rng.shuffle(labels)
        perm = [tuple(tuple(labels[x] for x in row) for row in p)[::rng.choice((-1,1))]
                for p in a+a]
        rng.shuffle(perm)
        c = cube(2,3)
        for flip in (0,1):
            pool = {labels[j]:((k>>j&1)*2+(c>>j&1),flip) for j in range(16,64)}
            stats = {}
            got = by_positions(perm,set(labels),pool,1000,3^flip,stats)
            assert got==(1-flip if end==42 else None)
            assert (end-1,4,False,None) in stats["trials"]
            assert (end-1,end-38,True,32*flip if end==42 else None) in stats["trials"]
        print("last fixed, suffix factorial, N, trials",end,factorial(63-end),m.size,stats,flush=True)


def full(end,flip):
    m,k = model(end)
    rows = rows_of(m)
    bits = np.frombuffer(m.lift(cube(2,3)),dtype=np.uint8)
    bits[m.marker] ^= flip
    per = (m.k//512)*flip
    if per:
        bits[m.fixed:m.finish].reshape(16,m.k,3)[:,1:1+per,:] ^= 1
    weight = int(bits.sum())
    assert weight<=m.t and 18*m.k>2*m.t
    canon = syndrome(rows,bits)
    assert ordered(rows,canon,m.marker,{})==1-flip
    assert read_bit(m,canon,MiniDecoder(2),{})==1-flip
    bridge(m,rows)
    delta = np.frombuffer(m.lift(k),dtype=np.uint8)
    assert delta[m.marker] and not any(syndrome(rows,delta))
    assert int((bits^delta).sum())>m.t
    sh,p,ri,ci = scramble(rows,m.marker,442*end+flip)
    word = np.empty_like(bits)
    word[ci] = bits
    del rows,bits,delta
    rhs = syndrome(sh,word)
    assert np.array_equal(np.frombuffer(rhs,dtype=np.uint8),np.frombuffer(canon,dtype=np.uint8)[ri])
    assert components(sh)==1
    assert ordered(sh,rhs,p,{}) is None
    print("end, flip, N, k, t, weight, restored references",end,flip,m.size,m.k,m.t,
          weight,1-flip,flush=True)
    old = {}
    assert bounded(sh,rhs,p,old) is None
    assert old["data"]==64 and old["terminals"]==16
    assert sorted(old["paths"])==sorted([len(s) for s in options(end)]*2)
    print("bounded reader refused",len(old["paths"]),flush=True)
    stats = {}
    answer = read(sh,rhs,p,stats)
    print("interpolated",answer,stats,flush=True)
    assert answer==(int(word[p]) if end==42 else None)
    assert (end-1,4,False,None) in stats["trials"]
    assert (end-1,end-38,True,32*per if end==42 else None) in stats["trials"]


if __name__=="__main__":
    supports()
    if "small" not in argv:
        for sign in (0,1):
            full(42,sign)
        if "loss" in argv:
            full(41,0)
