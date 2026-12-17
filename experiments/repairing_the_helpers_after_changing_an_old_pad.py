"""Affine versus quadratic responses to changing one independent old bit.

The two detector banks use small systematic codes with minimum distance
two in this finite control. The asymptotic argument uses good codes.
--full puts the extended old instance inside both signed physical prints.
"""
from itertools import combinations, product
from random import Random
from unittest.mock import patch
from sys import argv

import checking_the_old_clauses_under_every_proposed_power_address as physical
from charging_an_affine_bucket_on_the_genuine_signed_pair import (
    root_characters, parity, rename, relabel, satisfied, ternary,
)


def bit(x, i):
    return (x >> (i - 1)) & 1


def loss(rows, x):
    return sum(not any(bit(x, abs(i)) == (i > 0) for i in row)
               for row in rows)


def joint():
    """Two independent selectors and both ANDs in each path, given in full."""
    def pack(f):
        return sum(f(*[x >> i & 1 for i in range(6)]) << x for x in range(64))

    all_bits = (1 << 64) - 1
    columns = [all_bits] + [pack(lambda *xs: xs[i]) for i in range(6)]
    targets = []
    for h, a, b in (columns[1:4], columns[4:7]):
        columns.extend((h & a, h & a & b))
        targets.append((all_bits ^ h) & a & b)
    span = [0]
    for col in columns:
        span.extend([x ^ col for x in span])
    assert len(set(span)) == 2048
    bad = [[v ^ t for v in span] for t in targets]
    assert min(x.bit_count() for x in bad[0]) == 8
    missing = min((x | y).bit_count() for x in bad[0] for y in bad[1])
    assert missing == 15
    print("two shifted products, affine choices, best fits", len(span)**2, 64-missing, 64)


class Banks:
    def __init__(self):
        # Four initial pins give the easy off setting 1001. Bit 2 is the switch.
        # The proof replaces this easy four-bit base with a guarded obstruction.
        K = 5
        self.independent = 4 + 6*K
        self.count = self.independent
        self.rows = [c for i in (1,-2,-3,4) for c in ternary((i,), self.count)]
        for j in range(5,self.count+1):
            self.rows.extend(ternary((2,-j),self.count))
        self.ops = []
        self.edges = []
        self.control = []
        for source, other in ((5,5+3*K),(5+3*K,5)):
            names = list(range(source,source+3*K))
            if source == 5:
                names = [1,2,3,4] + names
            # Three disjoint parity checks, all coordinates in one check.
            coded = names[:]
            for i in range(3):
                value, *tail = names[i::3]
                for j in tail:
                    value = self.make("xor",value,j)
                coded.append(value)
            self.control.extend(coded)
            pairs = iter(combinations(range(other+K,other+3*K),2))
            for j,d in enumerate(coded):
                r = other + j % K
                for h in (self.make("xor",d,r),r):
                    a,b = next(pairs)
                    k = self.make("and",h,a)
                    t = self.make("and",k,b)
                    self.edges.append((d,h,a,b,k,t))
        assert len({(a,b) for _,_,a,b,_,_ in self.edges}) == len(self.edges)
        assert all(len(set(map(abs,c)))==len(c)==3 for c in self.rows)

    def make(self,op,a,b):
        self.count += 1
        c = self.count
        self.ops.append((op,a,b,c))
        for i,j in product(range(2),repeat=2):
            value = i ^ j if op == "xor" else i & j
            self.rows.append((a*(-1)**i,b*(-1)**j,c*(-1)**(1-value)))
        return c

    def complete(self,w):
        assert w.bit_length()<=self.independent
        for op,i,j,k in self.ops:
            a,b = bit(w,i),bit(w,j)
            w |= (a ^ b if op=="xor" else a & b) << (k-1)
        return w

    def correct(self,x,shift):
        """Keep every individual gate syndrome even away from the graph."""
        inc = shift
        for op,i,j,k in self.ops:
            a,b,s,t = bit(x,i),bit(x,j),bit(inc,i),bit(inc,j)
            delta = s ^ t if op=="xor" else (s & b) ^ (t & (a ^ s))
            inc |= delta << (k-1)
        return x ^ inc

    def syndromes(self,x):
        return tuple(bit(x,k) ^ (bit(x,i)^bit(x,j) if op=="xor"
                                 else bit(x,i)&bit(x,j)) for op,i,j,k in self.ops)

    def check(self):
        rng = Random(1878)
        w = self.complete(9)
        assert loss(self.rows,w)==0
        tries = 0
        for i in range(5,self.independent+1):
            shift = 1 << (i-1)
            assert loss(self.rows,self.correct(w,shift))==1
            for _ in range(20):
                r = rng.getrandbits(self.independent)
                for x in (self.complete(r),rng.getrandbits(self.count)):
                    y = self.correct(x,shift)
                    assert self.syndromes(x)==self.syndromes(y)
                    assert self.correct(y,shift)==x
                    assert loss(self.rows,y)-loss(self.rows,x)==(1-bit(x,2))*(1-2*bit(x,i))
                    tries += 1
        # Check the changed selectors even when both banks and all base bits move.
        shifts = [1<<j for j in range(self.independent)]
        shifts += [rng.randrange(1,1<<self.independent) for _ in range(500)]
        for v in shifts:
            x = self.complete(rng.getrandbits(self.independent))
            new = self.correct(x,v)
            assert not any(self.syndromes(new))
            toggled = [i for i in self.control if bit(x^new,i)]
            assert len(toggled)>=2
            for d in toggled:
                assert sum(bit(x^new,h) for j,h,*_ in self.edges if j==d)==1
        print("independent, old, clauses, syndrome controls, source moves",
              self.independent,self.count,len(self.rows),tries,len(shifts))

    def physical(self,delta,full):
        rng = Random(1878)
        cols = [rng.getrandbits(25) for _ in range(self.count+1)]
        # Toggle one coefficient on the first pinned one, not a supplied address.
        cols[1] ^= delta
        w = self.complete(9)
        val = [0]+[3*bit(w,i) for i in range(1,self.count+1)]
        predicted = physical.fold(cols[0])
        for i in range(1,self.count+1):
            if bit(w,i):
                predicted ^= physical.fold(cols[i])
        def encode(seed,paired):
            return (),cols,val,[0]*len(val),self.rows
        # The early printer normally also propagates 32 false substitutions.
        # We keep only the two genuine assignments in this test.
        with patch.object(physical,"encoding",encode), patch.object(physical,"PAIRS",()), \
             patch.object(physical,"PAD",8192):
            _,_,data,_ = physical.make(1878,False)
        rows,true,address,last = data
        assert predicted==address and loss(rows,true)==0
        print("proposed address by reading the four pins, early sites",predicted,last)
        if full:
            late = physical.late
            with patch.object(late,"PAD",8192):
                f,seed = late.circuit(400,source=lambda:data)
            n,C = f.full()
            names,signed = rename(n,C,Random(1878+delta))
            mask = sum(1<<(abs(names[f.tags[i,i]])-1) for i in range(8)
                       if root_characters()>>i & 1)
            a,b = (relabel(x,names) for x in f.pair(seed))
            assert a!=b and satisfied(signed,a,b)
            obs = parity(mask & (a^b))
            assert obs==1-(predicted&1)
            print("signed names, rows, predicted, observed diagonal test",n,len(C),predicted,obs)
        return predicted


if __name__=="__main__":
    joint()
    banks = Banks()
    banks.check()
    p,q = (banks.physical(i,"--full" in argv) for i in (0,1))
    assert p^q==1
