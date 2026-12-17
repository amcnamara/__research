"""Test the paired alignment criterion on planted and uninformative responses.

The proof uses polynomially capped Walsh lists. This tiny check evaluates
every coefficient, including all rejected reprints and wrong labels.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

from checking_eight_equal_gains_on_the_signed_public_diagonal import make_source, parity, satisfied
from what_the_joint_masks_of_reprinted_root_measurements_reveal import CHANGES, score, sign


def transform(z):
    h = list(z)
    d = 1
    while d < len(h):
        for a in range(0,len(h),2*d):
            for j in range(a,a+d):
                h[j],h[j+d] = h[j]+h[j+d],h[j]-h[j+d]
        d *= 2
    assert d == len(h)
    return [F(t,d) for t in h]


def signed():
    x = 10
    _,_,base,_ = make_source(x)
    masks = range(16)
    # S_0 - S_1 divided by two. Use the calibration of the literal
    # checker once per diagonal, including signs at the wrong root.
    table = {(j,t):score(c,t) for j,c in enumerate(CHANGES) for t in (0,1)}
    f = [[0]*16 for _ in masks]
    combined = 0
    for u,v in product(masks,repeat=2):
        rows,old,z,_ = make_source(x, first_row_delta=(u^v)<<1, second_row_delta=v<<1)
        assert satisfied(rows,old,old)
        assert z == base ^ parity(u&x)
        # The small source publicly pins x. This particular caller
        # can use it, but the criterion does not give x to the filter.
        orientation = parity(((x^v)&u) ^ (v&1)) ^ (base&1)
        scores = [table[(base ^ b)&7,orientation] * int(v!=0) for b in (0,1)]
        f[v][u] = (scores[0]-scores[1])/2
        assert scores[base^z] == sign(u&x)*f[v][u]
        combined += scores[base^z]
    hats = [transform(row) for row in f]
    tau = sum(hats[v][x^v]**2 for v in masks)/16
    assert combined == 0 and tau == F(15,1024)
    assert all(h[x]==0 for h in hats)

    # H(h,y) sums against side characters. Only u changes between calls.
    H = []
    for d in masks:
        row = transform([sum(f[v][u]*f[v][u^d] for u in masks)/16 for v in masks])
        assert all(row[y] == sign(x&d)*F(16*(y==d)-1,1024) for y in masks)
        H.append(row)
    for estimate in masks:
        w = transform([H[d][d&estimate] for d in masks])
        assert all(w[a]>=0 for a in masks)
        assert sum(w) == tau
        wrong = estimate^15
        for a in masks:
            target = sum(hats[v][a^(v&estimate)]**2 for v in masks)/16
            assert w[a] == target
            if w[a]:
                assert (a^x)&~wrong == 0
        assert (w[x]==0) == (estimate==0)
    print('raw source',len(rows),'trials',256,'direct',combined,'conditional',tau,
          'paired peak',H[0][0], 'wrong',H[0][1])


def anchor():
    # One three-bit symbol at each of six positions. Bad proposals may
    # depend on the exposed subset, and an incorrect seed is not repaired.
    n = 6
    goal = (3,5,1,4,6,2)
    def exposed(s,i):
        return s>>i & 1
    def draw(s,r):
        def label(i):
            if not exposed(s,i):
                return None
            if r == 0:
                return goal[i]
            if r == 1:
                return goal[i] ^ 7
            if r == 2:
                return goal[i] ^ (1 + (s>>1)%7 if i==0 else 0)
            return goal[i] ^ (3 if i==1 or not exposed(s,(i+1)%n) else 0)
        return tuple(label(i) for i in range(n))
    def errors(y):
        return sum(a is not None and a!=b for a,b in zip(y,goal))
    def agrees(y,a):
        return all(v is None or t is None or t==v for t,v in zip(y,a))
    population = Counter(draw(s,r) for s in range(1<<n) for r in range(4))
    good = {a:c for a,c in population.items() if not errors(a)}
    p = F(sum(good.values()),sum(population.values()))
    assert p >= F(1,4)
    for y in population:
        a = F(sum(c for seed,c in good.items() if agrees(y,seed)),sum(good.values()))
        assert a*p <= F(1,1<<errors(y))
    stats = Counter()
    tails = [F() for _ in range(n+1)]
    for seed,c in population.items():
        kept = {y:v for y,v in population.items() if agrees(y,seed)}
        votes = [Counter() for _ in goal]
        for y,v in kept.items():
            for i,j in enumerate(y):
                if j is not None:
                    votes[i][j] += v
        result = tuple(max(a,key=lambda k:(a[k],-k)) for a in votes)
        stats[not errors(seed),errors(result)] += c
        if errors(seed):
            continue
        mass = sum(kept.values())
        assert mass >= sum(good.values())
        for L in range(n+1):
            val = sum(v*max(0,errors(y)-L) for y,v in kept.items())
            tails[L] += F(c*val,mass*sum(good.values()))
    assert all(y*p**2 <= F(1,1<<L) for L,y in enumerate(tails))
    assert sum(v for (g,e),v in stats.items() if g and not e)>0
    assert sum(v for (g,e),v in stats.items() if not g and e)>0
    print('eligible',p,'first report good vs errors after voting',sorted(stats.items()))
    print('tails',tails)


def repeat():
    # A correct private estimate except for one complete group. The true
    # six-bit frequency vanishes; its one surviving neighbor decodes exactly.
    x = 0b111000
    masks = range(64)
    for wrong in range(6):
        err = 1<<wrong
        f = [[int(v&err != 0)*sign(u&(x^v)) for u in masks] for v in masks]
        hats = [transform(row) for row in f]
        w = [sum(hats[v][a^(v&~err)]**2 for v in masks)/64 for a in masks]
        assert w[x] == 0 and w[x^err] == F(1,2) and sum(w)==F(1,2)
        word, = (a for a in masks if w[a])
        assert (word&7).bit_count() <= 1 and (word>>3).bit_count() >= 2
    # One shared side bit spoofs every possible X on one fixed response.
    fake = transform([1]*64)
    for word in masks:
        assert sum(fake[word ^ (word*b)]**2 for b in (0,1))/2 >= F(1,2)
    print('one fully wrong group',6,'common bit alternatives',64)


if __name__ == '__main__':
    signed()
    anchor()
    repeat()
