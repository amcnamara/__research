"""Loss when a changed codeword can depend on the pad endpoints.

The small graph uses one exact Hamming shell for transparent exhaustive
checking. The proof at positive density uses Alon, Moitra and Sudakov.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb
from random import Random


def shell(w):
    # Hold fixed both the positions of disagreement and all equal bits.
    n = 1<<w
    d = w//2
    blocks = defaultdict(list)
    for x in range(n):
        for mask in range(n):
            if mask.bit_count()==d:
                blocks[mask,x&~mask].append((x,x^mask))
    all_edges = {e for block in blocks.values() for e in block}
    assert len(all_edges)==n*comb(w,d)
    crosses = 0
    for block in blocks.values():
        assert len(block)==1<<d
        for (x,y),(a,b) in permutations(block,2):
            assert x!=a and y!=b and (x,b) not in all_edges
            crosses += 1
    print("per side, edges, induced blocks, size, ordered cross checks",
          n,len(all_edges),len(blocks),1<<d,crosses)


def coordinate(i,bits):
    # Unit blocks followed by zero blocks in the high-to-low direction.
    size = 1<<i
    return ((1<<bits)-1)//((1<<size)+1)<<size


def prediction():
    # Two possible edges, six disjoint copies each. In all lanes the
    # old selector vanishes. A new output is free to select either
    # edge after observing the pad word. Other products are ignored.
    copies = 6
    width = 4*copies
    count = 1<<width
    all_bits = (1<<count)-1
    # Repeated division by a large integer would be slow. Build rows
    # by repeating the initial two runs via doubling instead.
    def row(i):
        size = 1<<i
        x = ((1<<size)-1)<<size
        while 2*size<count:
            x |= x<<(2*size)
            size *= 2
        return x
    X = [row(i) for i in range(width)]
    for i in range(9):
        assert X[i]==coordinate(i,count)
    assert all(x.bit_count()==count//2 for x in X)
    single = Fraction(3,4)**copies
    rng = Random(1878)
    results = []
    for mode in ("zero","mixed","reuse"):
        union = 0
        for j in (0,1):
            hit = all_bits
            for k in range(copies):
                pos = 2*(j*copies+(0 if mode=="reuse" else k))
                x,y = X[pos:pos+2]
                pred = 0
                if mode=="mixed":
                    if rng.getrandbits(1):
                        x ^= all_bits
                    if rng.getrandbits(1):
                        y ^= all_bits
                    for a in X+[all_bits]:
                        if rng.getrandbits(1):
                            pred ^= a
                hit &= all_bits^((x&y)^pred)
            if mode!="reuse":
                assert hit.bit_count()<=single*count
            union |= hit
        p = Fraction(union.bit_count(),count)
        if mode=="zero":
            assert p==1-(1-single)**2
        if mode=="reuse":
            assert p>4*single and p==Fraction(15,16)
        else:
            assert p<=2*single
        results.append((mode,str(p)))
    print("settings, fixed-edge price, adaptive hit fractions",count,single,results)


if __name__ == "__main__":
    for w in (4,6,8):
        shell(w)
    prediction()
