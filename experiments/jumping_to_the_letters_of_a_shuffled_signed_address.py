"""Uniformly shuffled slots, adaptive probes, and a fresh sign per product.

--print checks the reduced physical print via the signed generator. The
published roles in this check are used to audit the slots and both lifts.
The reader in the lower bound receives no positions.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from crossing_a_unique_triple_in_a_full_scan_of_the_signed_print import (
    admissible, bit, folded, pin, signed_pair, tap)


def source(letters, alphabet, graph, filler=6):
    count = len(letters)
    d = count//2
    assert count == 2*d and all(0 <= i < alphabet for i in letters)
    rows = []
    word = 0
    for i in range(4):
        rows.extend(pin(i, 0, (i+1) % 4, (i+2) % 4))
    flags = []
    slots = []
    n = 4
    for choice in letters:
        row = [1 << (n+i) for i in range(alphabet)]
        flags.append(row)
        word |= row[choice]
        n += alphabet
        rows.extend(pin(n, 0, 0, 1))
        rows.extend(pin(n+alphabet, 1, 0, 1))
        for i, x in enumerate(row):
            y = 1 << (n+i)
            z = y << 1
            if choice <= i:
                word |= z
            rows.extend((x|y|z, a*x|b*y|c*z)
                        for a,b,c in product(range(2), repeat=3) if a+b != c)
        n += alphabet+1
        slots.append((row[choice] | 12, 0))
    offset = n
    for i,j in graph:
        for x,y in product(flags[i], flags[d+j]):
            z = 1 << n
            n += 1
            if x & word and y & word:
                word |= z
            rows.extend((x|y|z, a*x|b*y|c*z)
                        for a,b,c in product(range(2), repeat=3) if a*b != c)
    for i in range(n, n+filler):
        rows.extend(pin(i, 0, 0, 1))
    for i,j,k in combinations(range(n, n+filler), 3):
        mask = (1 << i) | (1 << j) | (1 << k)
        rows.append((mask, mask))
    rows = slots + rows
    assert len(set(rows)) == len(rows)
    assert all(m.bit_count()==3 and word & m != f for m,f in rows)
    return rows, n+filler, word, offset


def printed():
    d, k = 2, 4
    graph = list(product(range(d), repeat=2))
    rng = Random(3024)
    probes = [rng.getrandbits(110) for _ in range(24)]
    frozen = None
    for a in product(range(k), repeat=2*d):
        rows,n,w,start = source(a,k,graph)
        if frozen is None:
            frozen = rows[2*d:]
        assert rows[2*d:] == frozen and n == 110
        for p in probes:
            v = p & ((1 << start)-1)
            sign = bit(w & v)
            for u,(i,j) in enumerate(graph):
                sign ^= (p >> (start + u*k*k + a[i]*k + a[d+j])) & 1
            assert sign == bit(p & w)
    print("letter words, fresh-row checks, old names, clauses", k**(2*d),
          k**(2*d)*len(probes), n, len(rows))
    if "--print" not in argv:
        return
    a = (1,0,2,3)
    rows,n,w,start = source(a,k,graph)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for j in range(5)]
    for j,r in enumerate(folded(parts)):
        parts[j][0] ^= bit((2*w+1) & r) ^ int(not j)
    keep = {}
    words = []
    rename, relabel = tap.rename, tap.relabel

    def find(size, clauses, random):
        perm, raw = rename(size, clauses, random)
        first = 9+tap.B
        keys = {perm[first+2], perm[first+3]}
        table = {perm[first+4+r*(2*k+1)+s]: (r,s)
                 for r,s in product(range(2*d),range(k))}
        hits = []
        for t,row in enumerate(raw):
            if keys.issubset(row):
                x, = set(row)-keys
                if x in table:
                    hits.append((t,table[x]))
        assert len(hits) == 2*d
        assert sorted(pair for _,pair in hits) == list(enumerate(a))
        keep.update(hits=hits,perm=perm,n=size)
        return perm,raw

    def watch(value, perm):
        assert value >> (9+tap.B-1) & ((1 << n)-1) == w
        out = relabel(value,perm)
        words.append(out)
        return out

    with patch.object(tap, "generator", admissible), patch.object(
            tap, "rename", find), patch.object(tap, "relabel", watch):
        signed_pair(rows,n,w,parts,1)
    assert len(words)==2 and words[0]!=words[1]
    print("shuffled letter slots, verified signed words",keep["hits"],len(words))


def boxes():
    # Every one of the 2^12 possible signs of the 3 present 2 by 2
    # tables. Count surviving corners also from support differences.
    graph = [(0, 0), (0, 1), (1, 1)]
    w = list(product(range(2), repeat=2))
    sheets = np.asarray(list(product([1,-1],repeat=12)),dtype='int64')
    A = np.ones((len(sheets),4,4),dtype='int64')
    for i,x in enumerate(w):
        for j,y in enumerate(w):
            for e,(s,t) in enumerate(graph):
                A[:,i,j] *= sheets[:,4*e+2*x[s]+y[t]]
    gram = A @ A.swapaxes(1,2)
    actual = Fraction(int((gram**2).sum()), len(sheets)*len(w)**4)
    ok = sum(all(x[i]==u[i] or y[j]==v[j] for i,j in graph)
             for x,u,y,v in product(w,repeat=4))
    assert actual == Fraction(ok,len(w)**4)
    tests = np.asarray(widen(4), dtype='int64')
    corr = abs((tests @ A) @ tests.T).max(axis=(1,2))
    assert (corr**4 <= (gram**2).sum(axis=(1,2))*4**4).all()
    print("table signs, four-corner expectation, optimized correlations",
          len(sheets), actual, Counter(corr.tolist()))


def widen(n):
    return list(product([1,-1], repeat=n))


def first_reads():
    # Fixed number of new labels, independent of the output-dependent
    # addresses. The second call may revisit the first.
    from itertools import permutations
    histories = Counter()
    addresses = Counter()
    for perm in permutations(range(6)):
        a = perm[0]
        j = 3*a % 6
        b = perm[j] if j else a
        j2 = (a + 2*b) % 6
        seen = []
        for pos in [0,j,j2,1,4,2,3,5]:
            if pos not in seen:
                seen.append(pos)
        histories[tuple(perm[i] for i in seen[:3])] += 1
        addresses[(j,a%2)] += 1
    assert set(histories.values()) == {6} and len(histories)==120
    assert addresses == Counter({(0,0):360,(3,1):360})
    print("three fresh responses, even and odd next addresses",
          len(histories),dict(addresses))


def path(word, order, r, step, salt):
    state = 0
    boundaries = []
    hit = [0]*len(word)
    for epoch in range(r):
        for j in range(step):
            pos = (salt[epoch*step+j] + 3*state) % len(order)
            role = order[pos]
            if role < len(word):
                hit[role] |= 1 << epoch
                data = word[role]
            else:
                data = role % 3
            state = (state + role*(j+1) + data + epoch) % 3
        boundaries.append(state)
    return tuple(boundaries),hit


def audit():
    d,k,r,step = 3,3,4,3
    chosen = (0,1,3,4)
    trials = failures = groups = collisions = nontrivial = broken = 0
    rng = Random(4187)
    for trial in range(20):
        order = list(range(13))
        rng.shuffle(order)
        salt = [rng.randrange(len(order)) for _ in range(r*step)]
        fibers = [defaultdict(set),defaultdict(set)]
        for w in product(range(k),repeat=2*d):
            trials += 1
            boundary,visits = path(w,order,r,step,salt)
            sketch = tuple(visits[i] for i in chosen)
            def value(red):
                count = sum(not (red & t) for t in sketch[:2])
                other = sum(not (~red & t) for t in sketch[2:])
                return min(count,other), count+other
            chosen_color = max(range(1 << r), key=value)
            left = [i for i in range(d) if not (visits[i] & chosen_color)]
            right = [i for i in range(d,2*d) if not (visits[i] & ~chosen_color)]
            if not left or not right:
                failures += 1
                continue
            i,j = left[0], right[0]
            exposed = tuple(x for u,x in enumerate(w) if u!=i and u!=j)
            key = (boundary,chosen_color,i,j,exposed)
            fibers[0][key,sketch].add((w[i],w[j]))
            fibers[1][key].add((w[i],w[j]))
        for group in fibers[0].values():
            x,y = map(set,zip(*group))
            groups += 1
            collisions += len(group)>1
            nontrivial += min(len(x),len(y))>1
            assert group == set(product(x,y))
        for group in fibers[1].values():
            x,y = map(set,zip(*group))
            broken += len(group)!=len(x)*len(y)
    assert nontrivial
    print("paths, misses, rectangle fibers, collisions, both sides vary, broken without sketch",
          trials, failures, groups, collisions, nontrivial, broken)



def selected():
    # Two epochs with no persistent state. The first reads x and then
    # a second left letter iff x=1. The second reads y, analogously.
    # The sample contains just those two possible later letters.
    by_visits = defaultdict(set)
    for x,y in product(range(2), repeat=2):
        left = [1, x]
        right = [2, 2*y]
        red, blue = 1,2
        if (red & left[1]) or (blue & right[1]):
            red,blue = blue,red
        if red==2:
            assert not (red & left[0]) and not (blue & right[0])
            by_visits[left[1],right[1]].add((x,y))
    assert len(by_visits)==3 and all(len(g)==1 for g in by_visits.values())
    coarse = set.union(*by_visits.values())
    X,Y = map(set,zip(*coarse))
    assert set(product(X,Y)) - coarse == {(0,0)}
    print("retained points, product after dropping the choice record",len(coarse),len(X)*len(Y))


if __name__=="__main__":
    boxes()
    first_reads()
    audit()
    selected()
    printed()
