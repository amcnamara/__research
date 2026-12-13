"""Exact pair inventories, unrecovered orientations, and two true shifted inputs."""

from collections import Counter,defaultdict
from itertools import product
from sys import argv

import numpy as np

from check_two_shore_relabellings_of_a_protected_regular_bit import (
    MiniDecoder, cube, read as ordered, read_bit, rows_of, scramble, small_layout, syndrome)
from interpolating_a_prescribed_tensor_at_the_forced_ranks import partial_orders
from reading_permuted_cubic_checks_with_one_swap_per_pair import (
    coeff, intervals, paired, read, solve)
from orienting_overlapping_ternary_paths_in_a_permuted_regular_prism import path
from regular_three_check_amplification_of_binary_tensor_triples import ExactRegular,TernaryLift
from witness_pencils import rank


def letter(t,a,b,c):
    v = 0
    for i,j,k in product(range(2),repeat=3):
        if (a>>i)&(b>>j)&(c>>k)&1:
            v ^= t[i+j+k]
    return v


def profile(t):
    return tuple(tuple(sorted(letter(t,a,b,z) for z in (c,c+1)))
                 for a,b,c in product(range(1,4),range(4),(0,2)))


def census():
    pairs = defaultdict(list)
    sums = Counter()
    split = Counter()
    masks = [(coeff(a,b,c),coeff(a,b,c+1))
             for a,b,c in product(range(1,4),range(4),(0,2))]
    for t in product(range(4),repeat=4):
        words = profile(t)
        pairs[words].append(t)
        sums[tuple(x^y for x,y in words)] += 1
        split[tuple(profile([x>>k&1 for x in t]) for k in (0,1))] += 1
    for key,values in pairs.items():
        st = {}
        answer = solve(4,2,list(zip(masks,key)),4,st)
        assert sorted(answer)==values and st["consistent"]
        assert 1<<st["free"]==len(values)
    total = Counter(map(len,pairs.values()))
    assert total=={1:244,2:6} and Counter(sums.values())=={4:64}
    assert Counter(split.values())=={1:196,2:28,4:1}
    assert pairs[profile((0,1,0,1))]==[(0,1,0,1)]
    assert pairs[profile((0,0,1,0))]==[(0,0,1,0),(0,0,1,1)]
    print("pairs, independent coefficient swaps, sums",
          total,Counter(split.values()),Counter(sums.values()),flush=True)


def supports():
    # Each successive pair of masks has all four possible bit combinations
    # among the five rows. The last two and first two names really tie.
    masks = [3,5,25,13,6,26,19,24,13,14,13,6,28,18,10,9,28,9,10,6,10,24]
    return [[16,17]+[18+2*j+(w>>i&1) for j,w in enumerate(masks)]+[62,63]
            for i in range(5)]


def model():
    m,k = small_layout()
    h = [sum(1<<j for j in s) for s in supports()]
    assert rank(h)==5 and all((v&k).bit_count()%2==0 for v in h)
    active = [i for i in range(64) if k>>i&1]
    short = [1<<i for i in range(64) if i not in active]
    short += [1|(1<<j)|(1<<w) for j,w in zip(active,active[1:])]
    for t in short:
        if rank(h+[t])>len(h):
            h.append(t)
    assert len(h)==63 and rank(h)==63
    return ExactRegular(TernaryLift(64,h,m.c.offset,0),m.triples),k


def check():
    m,k = model()
    print("N, k, t, R",m.size,m.k,m.t,m.c.rep,flush=True)
    pp = [path(s) for s in supports()]
    orientations = list(partial_orders(pp,set(range(64))))
    assert len(orientations)==2
    groups = [(v,v+1) for v in range(16,64,2)]
    for i,orient in enumerate(orientations):
        assert list(intervals(*orient,set(range(16,64))))==groups[::1-2*i]
    tests = 0
    for tie in (None,*range(16,64)):
        for b in (0,1):
            pool = {j:(2*(k>>j&1)+(cube(2,3)>>j&1),m.k//2 if j==tie else 0)
                    for j in range(16,64)}
            st = {}
            assert paired(pp,set(range(64)),pool,m.k,3^b,st,cap=1)==1-b
            assert all(t["sums"][0]<4 and t["singletons"][0]==0 for t in st["orders"])
            assert st["orders"][0]["free"]==0
            tests += 1
    print("all one-cell erasures, both signs",tests,flush=True)


def printed():
    m,k = model()
    assert 18*m.k>2*m.t and m.k%2==0
    rows = rows_of(m)
    delta = np.frombuffer(m.lift(k),dtype=np.uint8)
    assert delta[m.marker] and not any(syndrome(rows,delta))
    for flip in (0,1):
        bits = np.frombuffer(m.lift(cube(2,3)),dtype=np.uint8)
        bits[m.marker] ^= flip
        if flip:
            pos = m.fixed+3*m.k*(21-16)
            assert bits[pos]
            bits[pos:pos+3*(m.k//2):3] ^= 1
        expected = int(bits[m.marker])
        assert expected==1-flip and int(bits.sum())<=m.t<int((bits^delta).sum())
        canon = syndrome(rows,bits)
        reference = ordered(rows,canon,m.marker,{})
        nonlinear = read_bit(m,canon,MiniDecoder(2),{})
        print("flip, weight, opposite, references",flip,int(bits.sum()),int((bits^delta).sum()),
              reference,nonlinear,flush=True)
        assert reference==(None if flip else expected) and nonlinear==expected
        sh,p,ri,ci = scramble(rows,m.marker,29471+flip)
        word = np.empty_like(bits)
        word[ci] = bits
        rhs = syndrome(sh,word)
        assert p==1 and word[p]==expected
        assert np.array_equal(np.frombuffer(rhs,dtype=np.uint8),np.frombuffer(canon,dtype=np.uint8)[ri])
        assert ordered(sh,rhs,p,{}) is None
        st = {}
        got = read(sh,rhs,p,st)
        print("physical p, read, comparisons",p,got,st,flush=True)
        assert got==expected==st["projection"][0] and st["projection"][1]["rank"]==1
        assert st["paths"]==[26]*10
        assert st["fixed"][0] is None and st["aggregate"][0] is None
        assert all(t["sums"][0]==3 and t["singletons"][0]==0 for t in st["orders"])
        forward,reverse = sorted(st["orders"],key=lambda e:not e["consistent"])
        assert not reverse["consistent"]
        assert forward["pairs"]==24-flip and forward["free"]==0
        assert forward["deficits"]==[flip*m.k//2]
        del sh,word,ci,ri


if __name__=="__main__":
    census()
    check()
    if "small" not in argv:
        printed()
