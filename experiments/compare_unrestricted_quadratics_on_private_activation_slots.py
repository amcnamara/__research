"""Hostile checks for public polynomial reads after ownerwise encoding."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from read_a_forced_mark_from_many_owner_probes import (
    Many, Public, encode, encode_cell, missing_party,
)


def projections():
    for k in range(2, 9):
        top = (1<<k)-1
        expected = Counter(range(top))
        tested = 0
        for x in range(top+1):
            cells = encode(k, (x,), top, balanced=True)
            assert cells[-1] == x
            if x != top:
                assert Counter(cells) == expected
            else:
                assert cells.count(top) == 1
                assert all((u ^ top).bit_count() % 2 == 0 for u in cells)
                assert all(v == 2 for u, v in Counter(cells).items() if u != top)
            for i in range(k):
                # All smaller projections are marginals of these.
                rem = top ^ (1<<i)
                assert Counter(a & rem for a in cells) == Counter(a & rem for a in expected)
                # No other owner's slot depends on this bit.
                assert all((w ^ encode_cell(k, x ^ (1<<i), j)) & rem == 0
                           for j,w in enumerate(cells,1))
                tested += 1
        print("owners, slots per original column, projection tests", k, top, tested)


def held_out(k, a, r, history, samples):
    l = Many(k,a,r,len(history))
    p = Public(l.n)
    top = (1 << k) - 1
    count = 0
    for cells in samples:
        mask = l.mask(p, cells)
        trials = [p.trial(mask,l.h,b,history) for b in (0,1)]
        lifted = l.accepts(p, history, trials)
        support = {b for b in range(2) if top in cells[b]}
        assert set(lifted) == support
        for b in range(2):
            answer = l.higher(p,mask,b,range(l.length))
            assert answer == cells[b].count(top) % 2
            if b in support:
                addr = (cells[b].index(top)+1)*top-1
                x = lifted[b]
                assert x == l.word(history,b,addr)
                rows,_ = p.decode(trials[b])
                assert all(any(x[abs(t)-1] == int(t>0) for t in c) for c in rows)
                count += 1
    print("held out", k,l.n,len(p.clauses),len(l.slots),len(samples),count)


def slot_controls(l,p):
    # The 58 common clauses must really enforce one address and all copies.
    core = p.mask(l.base)
    owners = {p.order[c]:i for c,(i,_,_) in l.slots.items()}
    assert len(owners)==96
    confirmed = []
    for b,j in product(range(2),range(l.length)):
        w = l.word((), b, j)
        confirmed.append(w)
        rhs = p.trial(core,0,b)
        assert all(p.project(rhs,w))
        zero = {c for c in l.slots if all(w[abs(t)-1] == 1 for t in c)}
        assert {l.slots[c] for c in zero} == {(i,b,j) for i in range(l.k)}
    sat = {w for w in product((0,1),repeat=l.n)
           if all(any(w[abs(t)-1]==int(t>0) for t in c) for c in l.base)}
    assert sat == set(confirmed) and len(sat)==32
    return owners


def bank_truth(l,p,owners):
    """Truth sets over every pair of three-row, two-column inputs."""
    inputs = list(product(range(8),repeat=4))
    truth = {j:0 for j in owners}
    half = [[0]*l.length for _ in range(2)]
    blind = [0]*3
    expected = [0,0]
    weights = set()
    valid = Counter()
    for u,raw in enumerate(inputs):
        cells = raw[:2],raw[2:]
        bit = 1 << u
        s = tuple(t.count(7) for t in cells)
        if max(s)<=1:
            valid[s]+=1
        mask = l.mask(p,cells)
        weights.add(mask.bit_count())
        blocks = [[0]*l.length for _ in range(2)]
        for c,(i,b,j) in l.slots.items():
            v = p.order[c]
            if (mask >> v) & 1:
                truth[v] |= bit
            else:
                blocks[b][j] |= 1 << i
        for b in range(2):
            for j in range(l.length):
                if blocks[b][j]==7:
                    half[b][j] |= bit
            if s[b]==1:
                expected[b] |= bit
            for i in range(3):
                # At the last position of each block we have x itself.
                without = 7^(1<<i)
                assert Counter(v & without for v in blocks[b]) == Counter(
                    [t & without for t in range(7)]*2 + [0,0])
    assert len(weights)==1 and sum(valid.values())==3969
    full = (1 << len(inputs))-1
    for b in range(2):
        higher = 0
        for v in half[b]:
            higher ^= v
        assert higher == expected[b]
    # Validate independence of the observer from its own private bits by
    # flipping each of the four raw bits in turn.
    private = {}
    for j in truth:
        for u in range(len(inputs)):
            # Entry at a single site depends on that owner's raw bits only.
            for step in range(12):
                if owners[j] != step%3:
                    assert not ((truth[j] >> u) ^ (truth[j] >> (u ^ (1<<step)))) & 1
        private[j] = 1<<owners[j]
    tested = 0
    for t in range(3):
        for mon in combinations(truth,t):
            party = missing_party(l.k,mon,owners)
            assert all(private[j] != 1<<party for j in mon)
            value = full
            for j in mon:
                value &= truth[j]
            if tested % 3 == 2 or t<2:
                blind[party] ^= value
            tested += 1
    assert tested==4657
    for i,f in enumerate(blind):
        for u in range(len(inputs)):
            for j in range(4):
                assert not ((f >> u) ^ (f >> (u ^ (1<<(3*j+i))))) & 1
    print("paired masks",len(inputs),len(truth),sorted(weights),sorted(valid.items()),tested)
    # Opposite forced signs and a single live candidate in one original
    # address per half. One ordinary local polynomial can miss exactly
    # one nonwinner on one half and be correct on the other side.
    def chosen(mask, b, exc):
        # Read the last location in a seven-column block. The leading
        # degree-three terms in the two products cancel identically.
        word = sum((1 << i) for c,(i,h,j) in l.slots.items()
                   if (h,j)==(b,6) and not (mask >> p.order[c]) & 1)
        positive = int(word==7) ^ int(word==exc)
        return b if positive else 1-b
    scores = []
    for b,v in product(range(2),range(7)):
        cells = ((7,0),(v,0)) if b==0 else ((v,0),(7,0))
        mask = l.mask(p,cells)
        scores.append(sum(chosen(mask,g,r)==b for g,r in product(range(2),range(7))))
    assert scores == [13]*14
    assert all(sum((int(y==7)^int(y==exc)) for y in range(8))%2==0 for exc in range(7))
    # XOR over each of the identical-sized cubes kills every quadratic
    # monomial, even with the private columns substituted. The missing
    # double-hit point belongs to both cubes, so it cancels.
    odd = [i for i,(x,t,y,w) in enumerate(inputs)
           if t==w==0 and (x==7) != (y==7)]
    selector = sum(1<<i for i in odd)
    assert len(odd)==14
    for i,j in product(truth,repeat=2):
        assert (selector & truth[i] & truth[j]).bit_count()%2==0
    assert (expected[0]&selector).bit_count()==7
    print("sharp one probe",Counter(scores),"both signs")
    return inputs,truth


def prefix_stop(l,p,inputs,truth):
    # Work at actual addresses in the last column of both cyclic blocks.
    def read(i,b,j,u):
        c, = [c for c,t in l.slots.items() if t==(i,b,7*j+6)]
        return 1 ^ ((truth[p.order[c]]>>u)&1)

    def first(u):
        return (1-read(0,0,0,u)) & (1-read(0,0,1,u))

    def law(s):
        return [u for u,w in enumerate(inputs) if (w[:2].count(7), w[2:].count(7))==s]
    def mean(s, f):
        rows = law(s)
        return Fraction(sum(f(i) for i in rows),len(rows))

    P,Q,R = (1,0),(0,0),(0,1)
    masses = [mean(s, first) for s in (P,Q,R)]
    assert masses == [0,Fraction(16,49),Fraction(16,49)]
    costs = [mean(s, lambda u: 1 + 96*first(u)) for s in (P,Q,R)]
    assert costs[1] > 32*costs[0]
    # After aborting when Q(prefix)>2*P(prefix), before another probe,
    # all three clocks are one. Inspecting an individual corner law is
    # different from knowing the owner weights or projection counts.
    print("zero-mass prefix",masses,"untruncated costs",costs)


if __name__=="__main__":
    projections()
    l = Many(3,1,4)
    p = Public(l.n)
    owners = slot_controls(l,p)
    inputs,truth = bank_truth(l,p,owners)
    prefix_stop(l,p,inputs,truth)
    for k,a,r,h in [(3,1,4,0),(3,2,3,3),(4,2,4,1),(5,1,8,0)]:
        top = (1<<k)-1
        cases = [((top if i else 1, 2), (3, top if j else 4))
                 for i,j in product(range(2),repeat=2)]
        cases.append(((top, top), (0,0)))
        held_out(k,a,r,tuple(t%2 for t in range(h)),cases)
