"""A dependent shift at two adaptively selected terminals.
Use the reduced signed address chart, before applying the outer numbering.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from four_shifted_failure_lists_on_a_signed_address import (
    START, CHANGES, ROWS, failed, parity, score, sign, source, word,
)

# Change coefficients of A and B only, on the first share of each aggregate.
BASE, ADDRESS = source(0,0)[1:3]
TERMINALS = tuple(START+13+30*j for j in range(5))
OFFSET = sum((BASE>>(i-1)&1)<<j for j,i in enumerate(TERMINALS))
assert (ADDRESS,OFFSET) == (20,10)
GAIN = tuple(score(c,0)*8 for c in CHANGES)
assert GAIN == tuple(sign(j&1) for j in range(8))
assert [j for j,c in enumerate(CHANGES) if c & 2] == [2,3]

# Three independent root coordinates, then duplicated suffix shift.
H = tuple(j|((j&8)<<1) for j in range(16))
TAPS = (10,24)  # {1,3}, {3,4}
COST = {t:len({a&t for a in H}) for t in TAPS}
assert COST == {10:4,24:2}
for t in TAPS:
    kept = [a for a in H if not a&t]
    assert COST[t]*len(kept) == len(H)
    assert all(a^1 in kept for a in kept)

SELECTION = tuple(TAPS[1 in failed(word(x),ROWS)] for x in range(4))
assert SELECTION == (10,24,10,10)

def taps(r):
    return SELECTION[r[0]]

def change(r,a,u):
    return tuple(x ^ (u if a>>j&1 else 0) for j,x in enumerate(r))

def answers(r):
    return sum(parity(x)<<j for j,x in enumerate(r))

def value(v,t):
    # Units of 1/8. The correction is AND of both terminals and diagonal 1.
    z = (ADDRESS ^ v)&7
    return int(GAIN[z]) * (-1 if (v^OFFSET)&t==t and CHANGES[z]&2 else 1)

def check():
    raw = Counter()
    observed = Counter()
    total = scale = 0
    for r in product(range(4),repeat=5):
        v = answers(r)
        t = taps(r)
        raw[t] += value(v,t)
        assert sum(value(v^a,t) for a in H if not a&t) == 0
        total += 1
        for u,a in product(range(4),H):
            after = change(r,a,u)
            t = taps(after)
            b = parity(u)
            assert answers(after) == v^(a*b)
            scale += 1
            if t&a:
                continue
            assert (v^answers(after))&t == 0
            term = sign(u)*(value(v,t)-value(v^a,t))
            assert term == value(answers(after),t)-value(answers(after)^a,t)
            observed[t] += term
    true = F(sum(raw.values()),8*total)
    weighted = sum(F(COST[t]*observed[t],8*scale) for t in TAPS)
    by_size = F(4*sum(observed.values()),8*scale)
    no_weight = F(sum(observed.values()),8*scale)
    print('offset,raw,kept',OFFSET,raw,observed)
    print('base,trial,actual,index,by_size,unweighted',
          total,scale,true,weighted,by_size,no_weight)
    assert true == weighted == F(1,256)
    assert (by_size,no_weight) == (F(-3,128),F(-3,512))

if __name__=='__main__':
    check()
