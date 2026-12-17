"""Joint vs separate states and the two color prices, all sums exact."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import log2, prod


def law():
    # A uniform old pair, retained on the three nonzero settings.
    # Private fair mask, then four passes of alternating noisy updates.
    words = [(0,1), (1,0), (1,1)]
    joint, source, record = Counter(),Counter(),Counter()
    dist = {}
    for w in words:
        local = Counter()
        for s in [0,1]:
            for err in product([0,1],repeat=4):
                t = (s,)
                for i,e in enumerate(err):
                    t += (t[-1]^w[i%2]^e,)
                mass = Q(1,2)*prod(Q(1 if e else 7,8) for e in err)
                local[t] += mass
                for i in range(6):
                    source[w,t[:i]] += mass
                    record[t[:i]] += mass/3
                joint[w,t] += mass/3
        dist[w] = local
        assert all(sum(p for t,p in local.items() if t[i])==Q(1,2)
                   for i in range(5))
    assert sum(joint.values()) == 1
    inv = Counter()
    info = 0
    tail = Q()
    positive = Q()
    tests = 0
    for (w,t),p in joint.items():
        real = [source[w,t[:i+1]]/source[w,t[:i]] for i in range(5)]
        ref = [record[t[:i+1]]/record[t[:i]] for i in range(5)]
        ratio = [x/y for x,y in zip(real,ref)]
        assert prod(ratio) == source[w,t]/record[t]
        plus = prod(max(1,v) for v in ratio)
        info += float(p)*log2(prod(ratio))
        tail += p*(prod(ratio) >= 2)
        positive += p*(plus >= 4)
        for mask in range(32):
            left = [i for i in range(5) if mask>>i & 1]
            right = [i for i in range(5) if i not in left]
            inv[mask] += p/prod(ratio[i] for i in left)
            clipped = Q(1)
            for group in [left,right]:
                # Only paths selected by the indicated private outcomes.
                value = prod(real[i] for i in group)
                price = prod(ref[i] for i in group)
                restricted = value * Q(3,4)**len(group)
                cap = min(restricted, 4*price)
                assert plus > 4 or cap==restricted
                clipped *= cap
            assert clipped <= 16*record[t]
            tests += 1
    assert set(inv.values())=={Q(1)}
    print("all single states uniform, joint bits, ratio >=2, positive part >=4",
          info, tail, positive)
    print("color tests, exact inverse moments",tests,len(inv))
    assert info>0 and tail>0


def forbidden():
    # A terminal success arises without probing y on one private branch,
    # and on the alternative iff y=1. Record one successful state.
    full = (Q(1,4),1)
    ref = Q(5,8)
    direct = [min(1,ref/p)*Q(1,4) for p in full]
    local = [min(Q(1,4),ref) for _ in full]
    assert direct[0]!=direct[1] and local[0]==local[1]
    print("same retained paths, clipping by full vs restricted kernels",direct,local)


if __name__=="__main__":
    law()
    forbidden()
