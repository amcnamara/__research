"""Convert a supplied matrix product to a new order by prefix insertions.

The generic converter has no access to the Bell pairing or true singular
directions. Those occur only in the producer and independent controls.
"""
from fractions import Fraction as F
from itertools import permutations
from collections import Counter, defaultdict
from random import Random
import sys

from compressing_many_dense_sign_phases_under_a_true_state_tail_bound import (
    State, scale, sweep, isolated, flip, verifier, score, fwht,
)


def rotate(s, i, j):
    """Exact old bit j moved to position i. Every crossed bond pays four."""
    assert 0 <= i <= j < s.n
    if i == j:
        return s
    cores = s.pairs.copy()
    for t in range(i, j+1):
        pair = cores[t]
        l, r = len(pair[0]), len(pair[0][0])
        def move(b):
            z = [[0]*(r if t == j else 4*r) for _ in range(l if t == i else 4*l)]
            def write(a, c, old):
                for k, row in enumerate(pair[old]):
                    z[a*l+k][c*r:(c+1)*r] = row
            if t == i:
                for x in (0, 1):
                    write(0, 2*b+x, x)
            elif t == j:
                for u in (0, 1):
                    write(2*u+b, 0, u)
            else:
                for x in (0, 1):
                    for u in (0, 1):
                        write(2*u+b, 2*u+x, x)
            return z
        cores[t] = move(0), move(1)
    return State(cores)


def plan(order, target):
    assert len(order) == len(set(order)) == len(target) and set(order) == set(target)
    a = list(order)
    for i, wire in enumerate(target):
        j = a.index(wire)
        a.insert(i, a.pop(j))
        yield i, j, tuple(a)


def convert(state, order, target, tau, alpha):
    """Return the recompressed chain, its wire labels and paid dimensions."""
    stats = dict(power=0, lost=0, discarded=0, bond=0, shifted=0, steps=0, swaps=0)
    assert state.n == len(order)
    for i, j, current in plan(order, target):
        if j == i:
            continue
        raw = rotate(state, i, j)
        assert raw.norm == state.norm and raw.bond <= 4*state.bond
        stats['steps'] += 1
        stats['swaps'] += j-i
        stats['shifted'] = max(stats['shifted'], raw.bond)
        state = sweep(raw, tau, alpha, stats)
    return state, current, stats


def peak(order):
    live = set()
    top = 1
    for x in order:
        live.symmetric_difference_update({x//2})
        top = max(top, 1 << len(live))
    return top


def extremes(a, b):
    old = list(a)
    direct = via_swaps = peak(a)
    for i, j, current in plan(a, b):
        while i < j:
            old[j-1], old[j] = old[j], old[j-1]
            via_swaps = max(via_swaps, peak(old))
            j -= 1
        assert tuple(old) == current
        direct = max(direct, peak(current))
    return direct, via_swaps


def reversal(k):
    start = tuple(range(2*k))
    end = tuple(x for i in reversed(range(k)) for x in (2*i, 2*i+1))
    split = start[::2]+start[1::2]
    assert peak(start) == peak(end) == 2
    assert extremes(start, end) == (4, 4)
    assert extremes(start, split) == extremes(split, end) == (2**k, 2**k)
    return start, end


def restore(y, order):
    return sum((y >> j & 1) << k for j, k in enumerate(order))


def paired(k):
    pairs = []
    for i in range(k):
        pairs.append(([[1, 0]], [[0, 1]]))
        pairs.append(([[1],[0]], [[0],[-1 if i == 0 else 1]]))
    assert k % 2 == 0
    return scale(State(pairs), F(1, 1 << (k//2)))


def receiver(files):
    for k in (2, 6, 12, 24):
        reversal(k)
    n = 12
    old, target = reversal(n//2)
    s = paired(6)
    p, order, stats = convert(s, old, target, F(1, 2**20), F(1, 2**19))
    assert order == target
    out = p.phase(flip(isolated(n, 0))).hadamard(n)
    law = out.distribution(0, [[1]])
    restored = {restore(y, order): z for y, z in law.items()}
    initial = [s.amplitude(x) for x in range(1 << n)]
    initial[0] *= -1
    exact = {y: z*z/4096 for y, z in enumerate(fwht(initial))}
    tv = sum(abs(restored.get(y, 0)-v) for y, v in exact.items())/2
    assert tv == 0
    assert score(exact, files) == [F(121,1024), F(121,512), 0]
    assert all(abs(a-b) <= tv for a,b in zip(score(law, files), (F(1,1024), F(1,512), 0)))
    assert all(abs(a-b) <= tv for a,b in zip(score(restored, files), score(exact, files)))
    assert (stats["steps"],stats["swaps"],stats["shifted"],stats["bond"]) == (10,60,16,4)
    print("reversal", stats["steps"], stats["swaps"], "peak", stats["shifted"],
          "kept", stats["bond"], "TV", float(tv),
          "verified", list(map(float,score(restored,files))),
          "lost labels", list(map(float,score(law,files))), flush=True)


def crossing(d):
    # Integer purification of a state saturating the inequality.
    terms = Counter()
    for i in range(d):
        for a in range(d):
            terms[a,a,i,i] += 1
            terms[a,i,a,i] += 1
    norm = sum(w*w for w in terms.values())
    assert norm == 2*d*(d+1)
    def reduced(which):
        columns = defaultdict(list)
        for x, w in terms.items():
            i = tuple(x[k] for k in which)
            j = tuple(x[k] for k in range(4) if k not in which)
            columns[j].append((i, w))
        g = Counter()
        for block in columns.values():
            for u, a in block:
                for v, b in block:
                    g[u, v] += a*b
        return g
    ref = Counter()
    for a in range(d):
        for b in range(d):
            ref[(a,b),(a,b)] += 1
            ref[(a,a),(b,b)] += d+2
    assert reduced((0,1)) == reduced((0,2)) == ref
    assert reduced((3,)) == Counter({((i,),(i,)):2*(d+1) for i in range(d)})
    for i in range(d):
        for j in range(d):
            u = {(x,x,i) for x in range(d)}
            v = {(x,j,x) for x in range(d)}
            assert F(len(u & v),d) == F(i==j,d)
    tail = 1-F(1+d*(d+2),norm)
    assert 2*tail == 1-F(1,d)
    print("overlap",d,tail,tail,2*tail,flush=True)


def census():
    # Charge every prefix use; count even identity insertions here.
    n = 6
    order = tuple(range(n))
    rng = Random(711)
    weighted = State([tuple([[rng.choice((-3,-2,-1,1,2,3)) for _ in range(1 if j==n-1 else 2)]
                             for _ in range(1 if j==0 else 2)] for _ in range(2)) for j in range(n)])
    for i in range(n):
        for j in range(i,n):
            shifted = rotate(weighted, i, j)
            a = list(order)
            a.insert(i,a.pop(j))
            assert all(shifted.amplitude(y) == weighted.amplitude(restore(y,a)) for y in range(1<<n))
    cuts = 0
    for b in permutations(order):
        old, new = Counter(), Counter()
        for i, j, current in plan(order,b):
            target = set(b[:i+1])
            last = 0
            for k in range(1,n):
                prefix = set(current[:k])
                if k <= i+1:
                    assert prefix == set(b[:k])
                    new[k] += 1
                else:
                    end = max(prefix-target)+1
                    assert last < end < n
                    last = end
                    assert prefix == target | set(order[:end])
                    old[end] += 1
                    new[i+1] += 1
                cuts += 1
        assert max(old.values(),default=0) <= n
        assert max(new.values()) <= 2*n
    assert cuts == 21600
    print("conversion cuts", cuts, "labelled amplitudes", 21*64,flush=True)


def weak(files):
    # A non-product input whose true rank-one tails are small under every
    # permutation. Change order repeatedly before measuring the actual sign.
    n, big = 6, 2**31
    q = {0:big, 5:2, 3:3, 14:1}
    def core(i,b):
        z = [int(y >> i & 1 == b) for y in q]
        if not i:
            return [[v*w for v,w in zip(z,q.values())]]
        if i+1 == n:
            return [[x] for x in z]
        return [[t*int(a == b) for a,t in enumerate(z)] for b in range(len(q))]
    s = State([tuple(core(i,b) for b in (0,1)) for i in range(n)])
    assert s.norm == big**2 + 14
    s = scale(s, F(1,big))
    a, b = tuple(range(n)), (4,0,2,5,3,1)
    steps = total = 0
    for _ in range(8):
        s, result, stats = convert(s, a, b, F(1, 2**18), F(1, 2**18))
        assert result == b
        steps += stats["steps"]
        total += stats["discarded"]
        a,b = b,a
    assert s.bond == 1 and total > 0
    out = s.phase(flip(isolated(n, 0))).hadamard(n)
    approx = out.distribution(0, [[1]])
    truth = fwht(-big if i == 0 else q.get(i,0) for i in range(64))
    actual = {y:F(z*z,64*(big**2+14)) for y,z in enumerate(truth)}
    tv = sum(abs(actual[y]-approx.get(y,0)) for y in actual)/2
    assert 0 < tv < F(1,10**7)
    assert all(abs(x-y)<=tv for x,y in zip(score(actual,files),score(approx,files)))
    print("weak",steps,"discarded",total,"TV",float(tv),
          "verified",list(map(float,score(actual,files))),flush=True)


if __name__ == "__main__":
    for d in (2,3,4,8,16):
        crossing(d)
    census()
    files = verifier("--physical" in sys.argv)
    receiver(files)
    weak(files)
