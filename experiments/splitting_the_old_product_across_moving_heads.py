"""A planted inner product on the old cell selected by two one-hot rows.

The direct orbit check is over F2^4 and its odd-length realization.
The reduced --print test uses the literal role order only inside the
header and table. Name signs and within-clause order may change.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from crossing_a_unique_triple_in_a_full_scan_of_the_signed_print import (
    admissible, bit, folded, pin, propagator, reduced, signed_pair, tap,
    triples, unpack)


def ip(x, y):
    return bit(x & y)


def act(images, x):
    u = 0
    for i, a in enumerate(images):
        if x >> i & 1:
            u ^= a
    return u


def rotations():
    # Four columns of a change of basis and the inverse transpose.
    for images in permutations(range(1, 16), 4):
        out = [act(images, x) for x in range(16)]
        if len(set(out)) < 16:
            continue
        dual = [0]*16
        for b in range(16):
            dual[sum(ip(a,b) << j for j, a in enumerate(images))] = b
        yield out, dual


def orbit():
    bases = list(rotations())
    assert len(bases) == 20160
    span = [i+(bit(i) << 4) for i in range(16)]
    dual = [i ^ (31*bit(i)) for i in range(16)]
    assert all(ip(x,y) == ip(i,j) for i,x in enumerate(span)
               for j,y in enumerate(dual))
    assert not any(map(bit, span+dual))
    trials, checks = 0, 0
    for a,b,c in product(range(4),range(4),range(2)):
        if (a & b).bit_count() > 1:
            continue
        # Two unknown entries and two added local coordinates.
        left, right = a | 4, b | (4*c) | 8
        target = ip(a,b) ^ c
        law = Counter((g[left], h[right]) for g,h in bases)
        rows = [(i,j) for i,j in product(range(1,16), repeat=2)
                if ip(i,j) == target]
        assert set(law) == set(rows) and len(set(law.values())) == 1
        for p,t in product([0,1], repeat=2):
            for u,v in rows:
                x = span[u] ^ (31*p)
                y = dual[v] ^ (31*t)
                assert (bit(x),bit(y),ip(x,y)) == (p,t,target ^ (p*t))
                for r,s,m in product([0,1],repeat=3):
                    value = (r & bit(x)) ^ (s & bit(y)) ^ (m & ip(x,y))
                    assert value == (r & p) ^ (s & t) ^ (m & (target ^ (p*t)))
                    checks += 1
        trials += 1
    print("dual maps, planted or null cases, constant-pattern readings",
          len(bases), trials, checks)

    # Exact proposed versus true density for every possible 5-bit pair.
    # First choose the two parities uniformly, then the nonzero orbit.
    peaks = []
    for h in (0, 1):
        truth = [(x,y) for x,y in product(range(32),repeat=2) if ip(x,y) == h]
        factors = Counter((bit(x),bit(y)) for x,y in truth if x not in (0,31)
                          and y not in (0,31))
        weights = [Q(0) if x in (0,31) or y in (0,31)
                   else Q(1,4*factors[bit(x),bit(y)]) for x,y in truth]
        assert sum(weights) == 1
        peaks.append(max(weights)*len(truth))
    # Four cells per block. The asymptotic 1/2 mixture is too costly
    # at D=5. A smaller exact mixture works with the same old law.
    ratio = peaks[1]*peaks[0]**3
    assert 2 < ratio < 3
    print("cell ratios, four-cell good mass bound", *peaks, 1/ratio)


def inner_rows(q, blocks, d, rng):
    stride = 4*q+6+4*d
    prefix, rest, selected = [], [], []
    truth = 0
    # Fine bin i sends its left-hand members to i and the right-hand
    # members to i+block, at the same relative offsets. d = blocks here.
    assert blocks == d
    buckets = [[] for _ in range(d)]
    for h in range(blocks):
        p = h*stride
        for j in range(4):
            rest.extend(pin(p+j, 0, p+(j+1)%4, p+(j+2)%4))

        def flag(j):
            return 1 << (p+4+j)

        u = rng.randrange(q*q)
        selected.append(u)
        for a, pos in enumerate(divmod(u, q)):
            truth |= flag(a*q+pos)
            first = 2*q+(q+1)*a
            rest.extend(pin(p+4+first, 0, p, p+1))
            rest.extend(pin(p+4+first+q, 1, p, p+1))
            for j in range(q):
                x, y, z = flag(first+j), flag(a*q+j), flag(first+j+1)
                if j >= pos:
                    truth |= z
                for i,b,c in product([0,1],repeat=3):
                    if i+b != c:
                        rest.append((x|y|z, i*x|b*y|c*z))
        start = 4*q+2
        for cell in range(q*q):
            i,j = divmod(cell, q)
            pair = flag(i) | flag(q+j)
            while True:
                x,y = rng.getrandbits(d),rng.getrandbits(d)
                if ip(x,y) == (cell == u):
                    break
            if cell == u:
                payload = x, y
            # Within-bin positions are (block, ordered cell, side).
            for b in range(d):
                for side in [0,1]:
                    t = (b-h*side) % d
                    output = flag(start+d*side+t)
                    v = ((x,y)[side] >> t) & 1
                    buckets[b].append((pair|output, pair|((1-v)*output)))
        x, y = payload
        for j in range(d):
            a, b, c, s = [flag(start+j+i*d) for i in range(4)]
            truth |= (x >> j & 1)*a | (y >> j & 1)*b
            if (x & y) >> j & 1:
                truth |= c
            if bit((x & y) & ((2 << j)-1)):
                truth |= s
            prefix.append((a|b|c, a|b))
            for left in [a,b]:
                rest.extend((left|c|(1 << p), c|pad) for pad in [0, 1 << p])
            if j == 0:
                rest.extend((c|s|(1 << p), bad|pad) for bad in [c,s]
                            for pad in [0,1 << p])
            else:
                z = s >> 1
                for v,w,k in product([0,1],repeat=3):
                    if v ^ w ^ k:
                        rest.append((z|c|s, v*z|w*c|k*s))
        rest.extend(pin(p+stride-1, 1, p, p+1))
    rows = prefix+rest+sum(buckets, [])
    assert len(rows)==len(set(rows))
    assert all(a.bit_count()==3 and truth & a != b for a,b in rows)
    return rows, blocks*stride, truth, selected


def tour(header, runs, q):
    d = len(runs)
    winner = [0]*d
    count = [0]*d
    indicators = [dict() for _ in range(d)]
    for a,b in product(range(d),repeat=2):
        # Both heads advance in step. Nothing here uses the old truth,
        # a name permutation or the intermediate bits of the XOR.
        for j in range(d*q*q):
            h, cell = divmod(j,q*q)
            if (a+h)%d != b:
                continue
            left, right = runs[a][2*j], runs[b][2*j+1]
            gate = header[h*d+a]
            values = []
            for t in (left,right):
                ref, = [r for r in gate if abs(r) in set(map(abs,t))]
                values.append(int(-ref in t))
                for x in t:
                    if abs(x) != abs(ref):
                        indicators[h].setdefault(-x, set()).add(cell)
            if all(values):
                count[h] ^= 1
                winner[h] ^= cell
    assert all(count)
    seeds = []
    for h,u in enumerate(winner):
        assert len(indicators[h]) == 2*q
        seeds.extend(i if u in cells else -i for i,cells in indicators[h].items())
    return winner, seeds



def literal():
    rng = Random(68267)
    d,q = 4,2
    rows,n,w,selected = inner_rows(q,d,d,rng)
    blank = 2*d*q*q
    def check(raw):
        x = [raw[blank*i:blank*(i+1)] for i in range(d)]
        return x
    perm, _ = tap.rename(n, triples(rows), rng)
    def restore(row):
        v = [int(perm[abs(x)])*(1 if x>0 else -1) for x in row]
        rng.shuffle(v)
        return v
    data = list(map(restore, triples(rows)))
    got, seeds = tour(data[:d*d],check(data[-blank*d:]),q)
    assert got == selected and all(tap.bit(tap.relabel(w, perm), i) for i in seeds)
    print("old width, clauses, planted cells, signed flags", n, len(rows), got, len(seeds))
    if "--print" not in argv:
        return
    capture, reference = {}, []
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for j in range(5)]
    for j,r in enumerate(folded(parts)):
        parts[j][0] ^= bit((2*w+1) & r) ^ int(not j)
    rename, relabel, gate = tap.rename, tap.relabel, tap.product_gate

    def keep(size, clauses, random):
        perm, raw = rename(size, clauses, random)
        first = len(list(tap.group(9)))
        old = clauses[first:first+len(rows)]
        order = (old[:d*d]+clauses[:first]+old[d*d:-blank*d]+
                 clauses[first+len(rows):]+old[-blank*d:])
        assert len(order) == len(raw)
        # The test fixes an admissible ordering for the entire signed
        # print. Header and table slots give no unsigned name map.
        moved = np.asarray(order, dtype=np.int32)
        signed = np.sign(moved)*np.array([0,*perm[1:]],dtype=np.int32)[abs(moved)]
        capture["trial"] = size, signed[:,[2,0,1]], perm
        return perm, raw

    def watch(value, perm):
        u = relabel(value, perm)
        reference.append(u)
        return u

    def avoid(t,i,j,cap):
        if 1 <= i < j <= 6:
            yield (-i,-j,t)
            for x in (i,j):
                yield (-t,x,cap)
                yield (-t,x,-cap)
        else:
            yield from gate(t,i,j,cap)

    with patch.object(tap, "product_gate", avoid), patch.object(
            tap, "generator", admissible), patch.object(
            tap, "rename", keep), patch.object(tap, "relabel", watch):
        signed_pair(rows,n,w,parts,1)
    size, raw, perm = capture["trial"]
    got, seeds = tour(raw[:d*d],check(raw[-blank*d:]),q)
    assert got == selected
    # Resolve all padding except the old five-pattern step scopes.
    cut = raw[:-blank*d]
    keys = abs(cut)
    keys.sort(axis=1)
    a,b,c = keys.astype(np.int64).T
    markers = (a*(size+1)+b)*(size+1)+c
    order = np.argsort(markers)
    starts = np.r_[0,1+np.flatnonzero(np.diff(markers[order])),len(order)]
    lengths = np.diff(starts)
    assert lengths.max() == 5
    ids = np.repeat(lengths==5, lengths)
    clean,_ = reduced(size,cut[order[~ids]])
    guard = perm[9]
    hidden = cut[(cut == guard).any(axis=1) & (abs(cut) == abs(perm[1])).any(axis=1)]
    forced = hidden[(hidden != guard) & (abs(hidden) != abs(perm[1]))]
    # Retain the table too. The harness tries the right guard trial.
    run = propagator(size,np.vstack([clean,cut[order[ids]],raw[-blank*d:]]))
    start = run(np.zeros(size+1, dtype=np.int8),np.r_[seeds,-guard,forced],True)
    rest = np.flatnonzero(start[1:] == 0)+1
    sol = [run(start.copy(),s*rest[:1]) for s in [-1,1]]
    assert len(reference)==2
    for z in reference:
        vec = unpack(z,size)
        assert any(np.array_equal(vec,y) for y in sol)
        assert np.all((np.sign(raw) == vec[abs(raw)]).any(axis=1))
    print("deterministic slot order, signed lifts",got,len(raw),len(reference))


def visibility():
    # A zone belongs to one head until it uses its own next w moves.
    # A different moving head can meet this zone during the interval.
    trials = 0
    peak = 0
    rng = Random(426)
    for p in [2,3,4]:
        for r in [128,256]:
            w = 5
            L = 4*r*w
            for _ in range(8):
                start = [0]+[rng.randrange(L) for _ in range(p-1)]
                here = start.copy()
                used = [0]*p
                def bins(v):
                    return {i for i in range(r) if i*4*w <= v+w and v-w < (i+1)*4*w}
                zones = [bins(x) for x in start]
                entries = Counter(v for zone in zones for v in zone)
                adj = [set() for _ in range(r)]
                unions = []
                def event():
                    current = set().union(*zones)
                    unions.append(current)
                    for x in current:
                        adj[x].update(current-{x})
                event()
                for _ in range(w*r*r//(96*p)):
                    head = rng.randrange(p)
                    here[head] += (rng.choice([-1,1]) if 0 < here[head] < L-1
                                   else (1 if here[head] == 0 else -1))
                    used[head] += 1
                    if used[head] == w:
                        zones[head] = bins(here[head])
                        used[head] = 0
                        entries.update(zones[head])
                        event()
                    assert all(v//(4*w) in zone for v,zone in zip(here,zones))
                first = next(i for i in range(r)
                             if 3*p*entries[i] < r and 3*len(adj[i]) < r)
                never = set(range(r)) - adj[first] - {first}
                assert 2*len(never) >= r
                owners = [int(first in v) for v in unions]
                switches = sum(a != b for a,b in zip(owners,owners[1:]))
                assert switches <= 2*entries[first]
                assert all(not (first in v and never & v) for v in unions)
                trials += 1
                peak = max(peak, switches)
    # Explicit danger of charging contacts only to the head at the
    # distinguished bin. One head parks permanently, another sweeps.
    r = 64
    parked_zone = {0,1}
    met = set().union(*(parked_zone | {i} for i in range(2,r)))
    assert len(met) == r
    print("head schedules, owner-change peak, parked contacts for one entry",
          trials,peak,len(met)-1)

    # Cyclic shifts distribute one block across each bin at coarse
    # scales. No randomness in this deterministic layout.
    count = 0
    for R in [4,8,16]:
        for r in [2,4,8]:
            if r > R:
                continue
            d = R//r
            for left in range(r):
                for mask in range(1 << r):
                    if mask >> left & 1 or 2*mask.bit_count() < r:
                        continue
                    per = [sum((mask >> (((i+h)%R)//d)) & 1
                                for i in range(left*d,(left+1)*d)) for h in range(R)]
                    assert sum(4*v >= d for v in per)*3 >= R
                    count += 1
    print("light-bin and never-touched set tests",count)


if __name__=="__main__":
    orbit()
    visibility()
    literal()
