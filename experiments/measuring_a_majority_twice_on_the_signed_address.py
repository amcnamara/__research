"""Cauchy cancellation on a private row in the fixed signed print.

The three variable signs are the only old inputs. The fourth old name
is their majority. The full physical checks include all copies. At one
address coefficient we compare both tapes on each of the 32 proposed
addresses, with and without a tap on the varied chain.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    PAD, X, circuit, rename, relabel, parity, satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import (
    B, bit, group, make_source, ternary,
)


A = 9+B
START = A+8
RAW = START+5
REPLIES = tuple(START+5*j for j in range(1,6))
TOTALS = tuple(range(START+26,START+31))
OLD = range(8)


def majority(y):
    return int(y.bit_count()>=2)


def address(y,p):
    # A high constant, the three varying pins and their majority.
    w = 1 | y<<1 | majority(y)<<4
    return sum(parity(r&w)<<i for i,r in enumerate((5^p<<4,0,17,24,2)))


def instance(y,p):
    old = y | majority(y)<<3
    clauses,w,z,last = make_source(old,first_row_delta=p<<4)
    # Replace just the pin, leaving an ordinary deterministic majority.
    j = len(list(group(9)))+12
    assert clauses[j:j+4]==list(ternary((A+3 if majority(y) else -A-3,),PAD))
    clauses[j:j+4] = [(s*a,s*b,-s*(A+3))
                      for a,b in combinations(range(A,A+3),2)
                      for s in (-1,1)]
    assert z==address(y,p)
    assert all(any(bit(w,t) for t in row) for row in clauses)
    return clauses,w,z,last


def sign(x):
    return 1-2*(x&1)


def readings(y,p,z):
    _,w,actual,_ = instance(y,p)
    # The candidate substitution changes the answer for computing
    # every following sum. Its physical prefix is left as it was.
    v = {i:bit(w,i) for i in range(A,START+31)}
    old = v[RAW]
    v[RAW] ^= (z^actual)&1
    t = v[A+4]
    for a,b in zip(REPLIES,TOTALS,strict=True):
        t ^= v[a]
        assert t==bit(w,b)^((z^actual)&1)
        v[b] = t
    assert t==z&1
    v[RAW] = old
    return v


def aligned():
    held = 0
    dropped = 0
    for y,z in product(OLD,range(32)):
        a,b = (readings(y,p,z) for p in range(2))
        assert set(a)==set(b)
        common = set(a)-{RAW}
        assert all(a[j]==b[j] for j in common)
        held += len(common)
        assert a[RAW]^b[RAW]==majority(y)
        dropped += a[RAW]^b[RAW]
    print("aligned old and prefix values, raw differences",held,dropped)
    assert dropped==128


def cross():
    # Use the actual first aggregate and all affine coefficient
    # choices independently on the two prints. A sign evaluated
    # at the reserved physical answer is illegal in this comparison.
    paired = Counter()
    illegal = Counter()
    for a,b in product(range(16),repeat=2):
        t = u = 0
        for y in OLD:
            w = 1 | y<<1
            q = parity((a^b)&w)
            high = address(y,0)^address(y,1)
            assert high&1==majority(y)
            t += sign(high^q)
            u += sign(high^q^majority(y))
        paired[t] += 1
        illegal[u] += 1
    print("cross term on opposite coefficients",paired,illegal)
    assert paired=={4:64,0:128,-4:64}
    assert illegal=={8:16,0:224,-8:16}
    # Direct transform on several independent three-input blocks.
    # A fixed common nuisance is allowed to depend arbitrarily on y.
    for k in range(1,9):
        # The absolute best affine correlation factors. Averaging
        # over the difference pattern includes the zero pattern.
        num = sum(1<<(k-v.bit_count()) for v in range(1<<k))
        assert Fraction(num,4**k)==Fraction(3,4)**k


def change_bits(f,z):
    # Only the address part feeds the late protected computation.
    assert all(u<512 for u in f.R)
    raw = f.raw(X[z&7] | (z>>3)<<6)
    return sum(1<<i for i in f.direct(raw,positions=True))


def test():
    lamp = (A+3, REPLIES[1], TOTALS[0], TOTALS[3])
    f,_ = circuit(400,source=lambda:instance(0,0))
    base = instance(0,0)[0]
    n,rows = f.full()
    perm,clauses = rename(n,rows,Random(847))
    print("signed",n,len(clauses),flush=True)
    assert n==1110940
    del rows
    # Keep all unaffected locations and the ordering of each changed
    # triple. Only the 3 pin signs and 1 coefficient gate can vary.
    variants = {(y,p):instance(y,p) for y,p in product(OLD,range(2))}
    edits = sorted({j for v in variants.values()
                    for j,u in enumerate(v[0]) if base[j]!=u})
    assert len(edits)==16
    def label(x):
        return perm[x] if x>0 else -perm[-x]
    keys = {frozenset(map(label,base[j])):j for j in edits}
    sites = {abs(y) for k in keys for y in k}
    slots = {}
    for i,c in enumerate(clauses):
        if abs(c[0]) not in sites:
            continue
        j = keys.get(frozenset(c))
        if j is not None:
            assert j not in slots
            shape = tuple(map(label,base[j]))
            slots[j] = (i, tuple(shape.index(x) for x in c))
    assert set(slots)==set(edits)
    changes = [change_bits(f,z) for z in range(32)]
    loops = [abs(perm[f.tags[i,i]]) for i in range(8)]
    assert all(a.bit_count()==4 for a in changes)
    assert len(set(changes))==8
    score = {}
    truth = Counter()
    for (y,p),(alt,w,z,_) in variants.items():
        for j,(i,order) in slots.items():
            clauses[i] = tuple(label(alt[j][k]) for k in order)
        x0,x1 = (relabel(v,perm) for v in f.pair(w))
        assert satisfied(clauses,x0,x1)
        assert changes[z]==sum(bit(x0^x1,t)<<j for j,t in enumerate(loops))
        # A public affine loop parity and 2-bit correction, chosen via
        # two input bits in this fixed numbering. Reversal of the
        # common pin is deliberately left in the physical control.
        taps = perm[lamp[y&3]]
        assert bit(x0,abs(taps))==bit(x1,abs(taps))
        beta = sum(parity((1|y<<1)&((3*j+7*p+1)%16))<<j for j in range(8))
        trigger = (p+5*(y>>2))%8
        def cut(v):
            inputs = sum(bit(v,t)<<j for j,t in enumerate(loops))
            return parity(inputs&beta) ^ (bit(v,abs(taps)) & bit(v,loops[trigger]))
        actual = cut(x0)^cut(x1)
        for trial in range(32):
            v = readings(y,p,trial)
            hit = v[lamp[y&3]]^(taps<0)
            predicted = parity(beta&changes[trial])^(hit&(changes[trial]>>trigger))
            score[y,p,trial] = predicted
        assert actual==score[y,p,z]
        truth[z,actual] += 1
    difference = sum(32*score[y,p,address(y,p)]-sum(score[y,p,z] for z in range(32))
                     for y,p in variants)
    total = 0
    for u in range(1,32):
        total += sum(sign(parity((address(y,p)^z)&u))*score[y,p,z]
                     for y,p,z in score)
    assert total==difference
    print("verified signed trial scores",sorted(truth.items()),
          "signed difference",Fraction(difference,512))


if __name__=="__main__":
    aligned()
    cross()
    test()
