"""Two affine updates on the same numbered odd-power print.

The short graph from the earlier test does not meet the asymptotic rigidity
hypotheses.  --full writes and checks both signed prints, bit-sliced in RAM.
"""
from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from repairing_the_helpers_after_changing_an_old_pad import (
    bit, loss, physical, rename, root_characters,
)
from when_an_affine_change_moves_every_pad_at_the_genuine_address import Small
from testing_unequal_private_dimensions_on_two_signed_words import CORE

ALL = physical.ALL


def encoded(delta):
    b = Small()
    rng = Random(1878)
    cols = [rng.getrandbits(25) for _ in range(b.count+1)]
    cols[1] ^= delta

    def address(w):
        ret = cols[0]
        for j in range(1,b.count+1):
            if bit(w,j):
                ret ^= cols[j]
        return physical.fold(ret)

    w = b.complete(9)
    true = address(w)
    assert true==14+delta and not loss(b.rows,w)
    table = {}
    for i in range(1024):
        y = b.complete(11+(rng.getrandbits(24)<<4))
        assert loss(b.rows,y)==1
        table.setdefault(address(y),y)
        if len(table)==32:
            break
    assert len(table)==32
    vals = [0]
    for j in range(1,b.count+1):
        vals.append(3*bit(w,j)+sum(physical.PAIRS[z]*bit(x,j) for z,x in table.items()))

    def data(seed,paired):
        return (),cols,vals,[0]*len(vals),b.rows

    with patch.object(physical,"encoding",data), patch.object(physical,"PAD",8192):
        V,M,src,_ = physical.make(1878,False)
    assert src[2]==true
    return V,M,src


def change_guard(V):
    # Upper triangular translations into the private guard, variables
    # and helper positions. The actual translations use only old names.
    start = 9+physical.early.B
    g = 9
    assert V[start]==ALL
    assert all(V[i]==0 for i in range(g,g+physical.early.B))
    steps = {g:V[start]}
    Y = {i:V[start+3+i] for i in range(1,7)}
    steps.update({g+i:y for i,y in Y.items()})
    for j,(a,_,_) in enumerate(CORE):
        steps[g+7+j] = Y[abs(a)] ^ (ALL if a>0 else 0)
    expected = []
    for j in range(66):
        y = sum(((v>>j)&1)<<(i-1) for i,v in Y.items())
        p = loss(CORE,y)
        assert p>0
        expected.append(p)
    return steps,expected


def loss_counts(signed,literal):
    freq = Counter()
    mask = (1<<132)-1
    for x,y,z in signed:
        bad = mask^(literal[x]|literal[y]|literal[z])
        if bad:
            freq[bad] += 1
    return [sum(k*((bad>>j)&1) for bad,k in freq.items()) for j in range(132)]


def test(delta,full):
    V,M,src = encoded(delta)
    steps,charged = change_guard(V)
    if not full:
        cols = [None]+list(range(1,len(V)))
        signed = src[0]
    else:
        late = physical.late
        with patch.object(late,"PAD",8192):
            F,_ = late.circuit(400,source=lambda:src)
        physical.symbolic(F,V,M)
        n,rows = F.full()
        assert not any(M) and n==len(V)-1
        cols,signed = rename(n,rows,Random(1878+delta))
        # Translate aliases of the changed positions by the same old
        # linear forms. No wire elsewhere reads an active private value.
        for j,(op,args) in F.ops.items():
            if op=="copy" and args[0] in steps:
                steps[j] = steps[args[0]]
        assert len(steps)==2*physical.early.B

    literal = [0]*(2*len(V)-1)
    for j,a in enumerate(cols[1:],1):
        v = V[j]
        literal[a] = v | ((v^steps.get(j,0))<<66)
        literal[-a] = literal[a]^((1<<132)-1)
    losses = loss_counts(signed,literal)
    expected = [0,0]+[1]*64
    assert losses[:66]==expected
    assert losses[66:]==[a+b for a,b in zip(expected,charged)]
    print("sites, rows, address, real words, formal words, changed core loss histogram",
          len(V)-1,len(signed),src[2],2,64,sorted(Counter(charged).items()))
    if not full:
        return

    # Work on transported signed values only. The first pair in the lane
    # list gives the two constants in the competing certificate.
    differences = {}
    for i in range(1,len(V)):
        v = literal[i] & ALL
        change = (v^(v>>1)) & (ALL//3)
        if change:
            differences[i] = change
    assert set(differences).issubset({abs(cols[t]) for t in F.tags.values()})
    diagonal = [abs(cols[F.tags[i,i]]) for i in range(8)]
    d0 = next(i for i in diagonal if differences.get(i,0)&1)
    root = 0
    for i,p in enumerate(diagonal):
        if root_characters()>>i&1:
            root ^= differences.get(p,0)
    assert root&1==1-delta
    distinct = set()
    missed = 0
    for j in range(0,66,2):
        d = frozenset(p for p,v in differences.items() if (v>>j)&1)
        assert d
        distinct.add(d)
        if d0 in d:
            continue
        # For both orientations at a fixed difference, the update
        # A+B+d+c equals the corresponding verified genuine constant c.
        # Evaluate the absence test from literal positions that already
        # distinguish both real words from each proposed word.
        assert j>=2
        s = abs(cols[9+physical.early.B+1])
        assert all(((literal[s]>>a)^(literal[s]>>b))&1
                   for a in (0,1) for b in (j,j+1))
        # The two differences from c are not correction hints. Both
        # constants passed all signed tests above.
        for p in differences:
            for c in range(2):
                v = literal[p]
                assert (((v>>j)^(v>>(j+1))^(p in d)^(v>>c))&1)==((v>>c)&1)
        missed += 1
    assert missed==(20,4)[delta]
    print("original parity, true separating diagonal, distinct differences, missed cells",
          root&1,d0,len(distinct),missed)


def affine_boundary():
    # Distinct ordinary inputs and all possible true unordered pairs.
    # Check all directions, including the case where just one c is absent.
    counts = Counter()
    for A in range(8):
        for B in range(8):
            if A==B:
                continue
            for c in range(8):
                for e in range(c):
                    if A^B == c^e:
                        continue
                    x,y = [int(v not in (A,B)) for v in (c,e)]
                    assert -1 == -x-y+(x*y)**2
                    counts[x+y] += 1
    print("distinct-candidate boundary by absent constants",sorted(counts.items()))


if __name__=="__main__":
    affine_boundary()
    for shift in (0,1):
        test(shift,"--full" in argv)
