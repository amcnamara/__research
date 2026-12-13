"""Two prescribed signed replies, with and without connected padding."""
from sys import argv

import numpy as np
from check_two_shore_relabellings_of_a_protected_regular_bit import (
    MiniDecoder,cube,read as ordered,read_bit,rows_of,scramble,small_layout,syndrome)
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular,TernaryLift
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import path,infer,Refusal
from orienting_disconnected_cubic_checks_by_transitive_comparison import read,propagate
from reading_the_repeated_tensor_incidence_on_two_permuted_shores import small_read


def supports():
    j = [0,1,2,6,10,14,15]
    return [j+list(range(16,64)),sorted(j+[3,4,5]),sorted(j+[7,9]),
            sorted(j+[11,12,13]),[3,7,8,11,12],[4,5,8,9,13]]


def layout():
    m,ker = small_layout()
    x = [i for i in range(64) if ker>>i&1]
    release = {2,4,7,8,12,50}
    assert not set(x)&release
    h = [1<<i for i in range(64) if i not in x and i not in release]
    h += [(1<<x[0])|(1<<i)|1 for i in x[1:]]
    h += [sum(1<<i for i in row) for row in supports()]
    assert len(h)==63 and all((w&ker).bit_count()%2==0 for w in h)
    piv = {}
    for w in h:
        while w and w.bit_length() in piv:
            w ^= piv[w.bit_length()]
        assert w
        piv[w.bit_length()] = w
    return ExactRegular(TernaryLift(64,h,m.c.offset,0),m.triples),ker


def bridge(m,rows):
    """Replace the circulant with a connected padding of exactly the same size."""
    b = m.finish
    n = m.size
    first = b+5
    old = 2*m.c.unpadded
    assert rows[0,1]==old and n>first+6
    rows[0,1] = b
    rows[b:b+4] = b+np.array(((0,3,4),(1,3,4),(2,3,4),(0,1,2)))
    rows[b+4] = (old,first,first+1)
    rows[first] = (b+1,b+2,first+2)
    # Earlier starts remain correct. Only the two final triples wrap.
    rows[-2] = (n-2,n-1,first)
    rows[-1] = (n-1,first,first+1)
    assert np.all(np.bincount(rows.ravel(),minlength=n)==3)


def local():
    p = [path(s) for s in supports()]
    for paths in (p,p+p):
        try:
            infer(paths,set(range(64)))
        except Refusal as e:
            assert "disconnected" in str(e)
        else:
            raise AssertionError("connected comparator did not decline")
        stats = {}
        trial = propagate(paths,set(range(64)),stats)
        assert len(trial)==8 and tuple(range(64)) in trial
        print("support",len(paths),stats,len(trial),flush=True)


def components(rows):
    """Join roots meeting in a check, then compress the resulting forest."""
    root = np.arange(len(rows),dtype=np.int32)
    while True:
        names = root[rows]
        if np.array_equal(names[:,0],names[:,1]) and np.array_equal(names[:,0],names[:,2]):
            return int((root==np.arange(len(rows),dtype=np.int32)).sum())
        np.minimum.at(root,names,names.min(axis=1)[:,None])
        while not np.array_equal(root[root],root):
            root = root[root]


def run(use_bridge,flip,fixture=layout,paths=supports,connected=False):
    m,ker = fixture()
    rows = rows_of(m)
    print("N,t,k,fixed,R",m.size,m.t,m.k,m.fixed,m.c.rep,flush=True)
    bits = np.frombuffer(m.lift(cube(2,3)),dtype=np.uint8)
    bits[m.marker] ^= flip
    if flip:
        bits[m.fixed:m.finish].reshape(16,m.k,3)[:,2:2+m.k//512,:] ^= 1
    weight = int(bits.sum())
    assert weight<=m.t and 18*m.k>2*m.t
    canon = syndrome(rows,bits)
    assert ordered(rows,canon,m.marker,{})==1-flip
    assert read_bit(m,canon,MiniDecoder(2),{})==1-flip
    if use_bridge:
        bridge(m,rows)
        assert syndrome(rows,bits)==canon
    delta = np.frombuffer(m.lift(ker),dtype=np.uint8)
    assert delta[m.marker] and not any(syndrome(rows,delta))
    assert int((bits^delta).sum())>m.t
    shuffled,mark,ri,ci = scramble(rows,m.marker,46815+2*use_bridge+flip)
    if connected:
        count = components(shuffled)
        print("components from actual incidence",count,flush=True)
        assert count==2-int(use_bridge)
    word = np.empty_like(bits)
    word[ci] = bits
    del rows,bits
    rhs = syndrome(shuffled,word)
    assert np.array_equal(np.frombuffer(rhs,dtype=np.uint8),np.frombuffer(canon,dtype=np.uint8)[ri])
    assert ordered(shuffled,rhs,mark,{}) is None
    print("connected, flip, weight, granted restored readers",use_bridge,flip,weight,1-flip,flush=True)
    old = {}
    assert small_read(shuffled,rhs,mark,old) is None
    assert old["data"]==64 and old["terminals"]==16
    assert sorted(old["paths"])==sorted([len(s) for s in paths()]*2)
    print("old connected orientation refused",old,flush=True)
    stats = {}
    got = read(shuffled,rhs,mark,stats)
    assert got==int(word[mark])==1-flip
    assert stats["orders"]==8 and stats["valid"]>=1
    assert stats["minority"]==48*(m.k//512)*flip
    print("new",got,stats,flush=True)


if __name__=="__main__":
    local()
    for attached in (True,False):
        if not attached and "ordinary" not in argv:
            continue
        for flip in (0,1):
            run(attached,flip)
