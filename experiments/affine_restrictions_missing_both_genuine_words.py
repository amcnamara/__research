"""The rank-r anchor comparison on the same full physical signed layouts.

One lane for each output measurement, fixed pad choice and base word,
plus the two actual words. All 1,024 proposed outputs miss both true words.
"""
from collections import Counter
from random import Random
from sys import argv
from unittest.mock import patch

from affine_updates_of_two_genuine_measured_words import Small, encoded, bit, loss, physical, rename


def repeat(x,d,t):
    return x*(((1<<(d*t))-1)//((1<<d)-1))


N = 1026
ALL = (1<<N)-1
BLOCKS = repeat(32767,16,64)<<2


def lanes(delta):
    V,M,src = encoded(delta)
    b = Small()
    rng = Random(1878)
    cols = [rng.getrandbits(25) for _ in range(b.count+1)]
    cols[1] ^= delta

    # Preserve the true pair, then take the first endpoint at each
    # prescribed reading. Independent variables b have period sixteen.
    V = [(v&3) | sum(((v>>(2+2*z))&1)*(((1<<32)-1)<<(2+32*z)) for z in range(32))
         for v in V]
    anchor = [b.complete(i+(u<<4)) for u in (2,3) for i in range(16)]
    start = 9+physical.early.B
    end = start+b.count-1
    for j in range(1,b.count+1):
        x = start-1+j
        V[x] = (V[x]&3)|(repeat(sum(bit(w,j)<<i for i,w in enumerate(anchor)),32,32)<<2)
    # Independently recalculate all prefixes and all terminal sums.
    # Leave each received measured output and its downstream power
    # computations alone. The terminal equality can therefore fail.
    pos = end+5
    for j,t in enumerate(physical.early.TAPS):
        tot = 0
        leaves = []
        for c in range(j*5,(j+1)*5):
            pos += 1
            curr = ALL*((cols[0]>>c)&1)
            V[pos] = curr
            for i in range(1,b.count+1):
                pos += 1
                if (cols[i]>>c)&1:
                    curr ^= V[start+i-1]
                V[pos] = curr
            leaves.append(curr)
        for a in leaves:
            pos += 1
            tot ^= a
            V[pos] = tot
        assert V[t]&3==tot&3
    charges = []
    for i,w in enumerate(anchor):
        pred = (9^(i%16)).bit_count()+((2+i//16).bit_count() if not i&2 else 0)
        assert loss(b.rows,w)==pred>0
        v = cols[0]
        for j in range(1,b.count+1):
            if bit(w,j):
                v ^= cols[j]
        charges.append((physical.fold(v),pred))
    return V,M,src,charges


def check(delta,full):
    V,M,src,charges = lanes(delta)
    if full:
        late = physical.late
        with patch.object(late,"PAD",8192):
            F,_ = late.circuit(400,source=lambda:src)
        with patch.object(physical,"ALL",ALL), patch.object(physical,"SECOND",2):
            physical.symbolic(F,V,M)
        n,rows = F.full()
        cols,signed = rename(n,rows,Random(1878+delta))
    else:
        cols = [None]+list(range(1,len(V)))
        signed = src[0]

    # At each anchor, after any relabeling the sixteen values must
    # differ as an affine function of the four retained base bits.
    # Its linear part is identical at every prescribed answer.
    patterns = set()
    for a in range(16):
        w = sum(((a&i).bit_count()%2)<<i for i in range(16))
        patterns.add((w^(w>>1))&32767)
    allowed = {repeat(x|(y<<16),32,32)<<2 for x in patterns for y in patterns}
    literal = [0]*(2*len(V)-1)
    for j,p in enumerate(cols[1:],1):
        v = V[j]
        assert ((v^(v>>1))&BLOCKS) in allowed
        literal[p]=v
        literal[-p]=v^ALL
    errors = Counter()
    for x,y,z in signed:
        bad = ALL^(literal[x]|literal[y]|literal[z])
        if bad:
            errors[bad] += 1
    assert all(mask&3==0 for mask in errors)
    levels = Counter()
    consistent = 0
    for z in range(32):
        for i,(dest,L) in enumerate(charges):
            j = 2+32*z+i
            violations = sum(k*((mask>>j)&1) for mask,k in errors.items())
            assert violations==L+(z^dest).bit_count() and violations>0
            levels[violations]+=1
            consistent += int(dest==z)
    assert consistent==32
    print("positions, rows, address, true, maps, preimages, consistent, loss range",
          len(V)-1,len(signed),src[2],2,64,sum(levels.values()),consistent,min(levels),max(levels))


if __name__=="__main__":
    for delta in (0,1):
        check(delta,"--full" in argv)
