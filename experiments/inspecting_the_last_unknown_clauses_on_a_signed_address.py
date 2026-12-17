"""Two posterior controls and a direct erasure check on a reduced print.

--print supplies deliberately chosen omissions and one correct guess branch.
Only the checker selecting the tests has the complete print and its words.
The asymptotic probability of the branch is accounted for in the note.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from twisting_the_reserved_measurement_by_public_sign_tables import (
    admissible, bit, folded, signed_pair, tap)


def choose_slot(u, past):
    free = sorted(set(range(5)) - past.keys())
    return free[(u+sum((i+1)*(v+1) for i, v in past.items())) % len(free)]


def shuffled(h, u):
    # The digit 6+u is the exterior clause. The other two groups
    # contain the two surviving entries of three possible labels each.
    return [6+u] + [3*i+a for i, x in enumerate(h) for a in range(3) if a != x]


def transcripts():
    H = list(product(range(3), repeat=2))
    calls = 0
    for u in range(4):
        got, streamed = Counter(), Counter()
        prefixes = defaultdict(Counter)
        for h in H:
            for w in permutations(shuffled(h, u)):
                seen, reply = {}, {}
                for j in range(3):
                    i = choose_slot(u, seen)
                    seen[i] = w[i]
                    i = choose_slot(u, reply)
                    reply[i] = w[j]
                got[tuple(seen.items()), h] += 1
                streamed[tuple(reply.items()), h] += 1
                prefixes[tuple(min(6, v) for v in reply.values())][h] += 1
                calls += 1
        assert got == streamed
        assert {r[0][0] for r, h in got} == {u}
        for w, counts in prefixes.items():
            poss = [h for h in H if all(3*i+x not in w for i, x in enumerate(h))]
            assert set(counts) == set(poss) and len(set(counts.values())) == 1
        if not u:
            base = prefixes
        assert base == prefixes
    # Conditioning on leaving one unread, determined by the first
    # reply and a fresh bit, changes a zero correlation to one.
    vals = [(u, x) for u, x in product(range(2), repeat=2)]
    assert sum((-1)**(x ^ u) for u, x in vals) == 0
    assert all(x == u for u, x in vals if (x ^ u) == 0)
    print("adaptive histories, fixed streams, visited first slots", calls, len(base), 4)
    return {tuple(sorted(c)) for c in base.values()}


def hashes(fibres):
    # Pairwise-independent two-bit address at each pair of hidden labels.
    # Use two disjoint reserved choices. Pay for selection after the draw.
    rows = np.arange(128)
    stats = Counter()
    for fibre in sorted(fibres):
        m = len(fibre)
        words = [1 | (2 << a) | (16 << b) for a, b in fibre]
        codes = np.array([[bit(r & w) for w in words] for r in rows], dtype=np.int64)
        z = (codes[:, None] + 2*codes).reshape((-1, m))
        vectors, count = np.unique(z, axis=0, return_counts=True)
        v = vectors[:, None] ^ vectors ^ np.array([w % 4 for w in words])
        offers = np.zeros((*v.shape[:2], 2), dtype=np.int64)
        for e in range(2):
            # A correction can read the unreserved part at every target.
            # Swap axes with the code. The untouched seed varies first.
            for j in range(4):
                weight = 1-2*(((vectors+1+j) ^ words) >> 1 & 1)
                value = ((4*(v == j)-1)*weight).sum(axis=2)
                assert np.all(count @ (value*value) == 3*m*len(z))
                offers[:, :, e] += abs(value if e == 0 else value.T)
            sq = count @ (offers[:, :, e]**2) @ count
            assert Q(int(sq), 16*m*m*len(z)**2) <= Q(3, m)
        best = offers.max(axis=2)
        assert Q(int(count @ (best*best) @ count), 16*m*m*len(z)**2) <= Q(6, m)
        stats[m] += 1
    print("posterior sizes and cases, seeds per code", sorted(stats.items()), len(z))


def tail():
    for q in range(1, 9):
        n = q**3+7
        for r in range(n+1):
            exact = sum(Q(comb(q, a)*comb(n-q, r-a), 2**a*comb(n, r))
                        for a in range(min(q, r)+1))
            thinned = sum(Q(comb(q, j)*comb(n-j, r), 2**q*comb(n, r))
                          for j in range(q+1))
            assert exact == thinned <= ((1+Q(n-1, n)**r)/2)**q
    print("active-slot thinning through", q, "letters and", n, "positions")


def pin(i, b, r, s):
    x = 1 << i
    return [(x | (1 << r) | (1 << s), ((1-b) << i) | (j << r) | (k << s))
            for j, k in product(range(2), repeat=2)]


def dense(q, rng):
    # Two pinned rows and q output values, one active cell per output.
    n = 3*q+4
    a, b = 3, q-2
    w = (1 << a) | (1 << (q+b))
    rows = []
    for i in range(2*q):
        rows.extend(pin(i, (w >> i) & 1, 3*q, 3*q+1))
    for i in range(4):
        rows.extend(pin(3*q+i, 0, 3*q+(i+1)%4, 3*q+(i+2)%4))
    for i, j, k in product(range(q), repeat=3):
        s = (1 << i) | (1 << (q+j))
        out = 1 << (2*q+k)
        t = rng.getrandbits(1)
        rows.append((s | out, s | ((1-t)*out)))
        if (i, j) == (a, b):
            w |= t*out
    assert all(w & r != f for r, f in rows)
    return rows, n, w, (a*q+b)*q + 4*(2*q+4)


def holes(q, b, rng):
    d = 3*q*b
    p = d+3*(q+1)*b
    rows = []
    w = 0
    for i in range(3*b):
        a = rng.randrange(q)
        w |= 1 << (i*q+a)
        r = d+(q+1)*i
        rows.extend(pin(r, 0, p, p+1))
        rows.extend(pin(r+q, 1, p, p+1))
        for j in range(q):
            u, v, t = 1 << (r+j), 1 << (i*q+j), 1 << (r+j+1)
            w |= (j >= a)*t
            for x, y, z in product(range(2), repeat=3):
                if x+y != z:
                    rows.append((u | v | t, x*u | y*v | z*t))
    for i in range(4):
        rows.extend(pin(p+i, 0, p+(i+1)%4, p+(i+2)%4))
    start = len(rows)
    for i, x, y, z in product(range(b), range(q), range(q), range(q)):
        s = ((1 << x) | (1 << (q+y)) | (1 << (2*q+z))) << (3*q*i)
        if w & s != s:
            rows.append((s, s))
    assert all(w & r != f for r, f in rows)
    return rows, p+4, w, start

def find_candidates(rows, heavy):
    triples = set()
    adj = defaultdict(set)
    for row in rows:
        if all(abs(x) in heavy for x in row):
            edge = frozenset(-int(x) for x in row)
            triples.add(edge)
            for i in edge:
                adj[i].update(edge - {i})
    assert len(adj) == len(heavy)
    parts = []
    while adj:
        a = min(adj)
        b = min(adj[a])
        c = min(adj[a] & adj[b])
        blocks = [sorted(adj[i] & adj[j]) for i, j in [(a, b), (b, c), (a, c)]]
        choices = [frozenset(x) for x in product(*blocks) if frozenset(x) not in triples]
        parts.append(choices)
        for i in sum(blocks, []):
            del adj[i]
    return [frozenset().union(*v) for v in product(*parts)]


def hole_check():
    q, b = 7, 3
    rules, n, word, start = holes(q, b, Random(12))
    erased = [start, start+8, start+q**3]
    rows = [tuple((-1 if f >> i & 1 else 1)*(i+1) for i in range(n) if r >> i & 1)
            for j, (r, f) in enumerate(rules) if j not in erased]
    perm, raw = tap.rename(n, rows, Random(413))
    # In this reduced old-only list the two common padding bits are
    # above the degree band, not below it as in the growing test.
    deg = Counter(abs(x) for row in raw for x in row)
    heavy = {i for i in deg if q*q-3 <= deg[i] <= q*q+5}
    assert heavy == {abs(perm[i+1]) for i in range(3*b*q)}
    choices = find_candidates(raw, heavy)
    active = frozenset(perm[i+1] for i in range(3*b*q) if word >> i & 1)
    assert len(choices) == 6 and choices.count(active) == 1
    print("old hole clauses, erased, choices, correct", len(rules), len(erased),
          len(choices), choices.count(active))



def reduced(n, triples):
    ids = abs(triples)
    canonical = np.take_along_axis(triples, ids.argsort(axis=1), axis=1)
    i, j, k = abs(canonical.T).astype(np.int64)
    keys = (i*(n+1)+j)*(n+1)+k
    order = keys.argsort()
    begin = np.r_[0, 1+np.flatnonzero(np.diff(keys[order])), len(keys)]
    span = np.diff(begin)
    assert span.max() <= 4
    result = [canonical[order[begin[:-1][span == 1]]]]
    ctr = Counter()
    for count in [2, 3, 4]:
        at = begin[:-1][span == count]
        t = canonical[order[at[:, None]+np.arange(count)]]
        f = np.sum((t < 0)*[1, 2, 4], axis=2)
        if count == 2:
            diff = f[:, 0] ^ f[:, 1]
            for j in range(3):
                t[diff == (1 << j), :, j] = 0
            # One varying bit gives a padded binary. Keep both copies.
            result.append(t.reshape((-1, 3)))
            continue
        if count == 3:
            last = np.bitwise_xor.reduce(f, axis=1)
            f = np.column_stack([f, last])
            extra = abs(t[:, 0]) * np.where(last[:, None] & [1, 2, 4], -1, 1)
            t = np.concatenate([t, extra[:, None].astype(np.int32)], axis=1)
        else:
            assert not np.bitwise_xor.reduce(f, axis=1).any()
        # Coordinates absent from the affine equation are padding.
        for j in range(3):
            alt = f[:, 0] ^ (1 << j)
            both = (f == alt[:, None]).any(axis=1)
            t[both, :, j] = 0
        if count == 3:
            ctr.update(map(int, (t[:, 0] != 0).sum(axis=1)))
        result.append(t.reshape((-1, 3)))
    print("repaired quartets by effective arity", sorted(ctr.items()))
    return np.vstack(result), ctr


def propagator(n, clauses):
    ids, sig = abs(clauses), np.sign(clauses)
    triggers = (ids.ravel().argsort(kind="stable")//3).astype(np.int32)
    ends = np.r_[0, np.bincount(ids.ravel(), minlength=n+1).cumsum()]

    def run(val, seeds, begin=False):
        indices = slice(None) if begin else None
        while True:
            if len(seeds):
                x = abs(seeds)
                val[x] = np.sign(seeds)
                assert np.all(val[x] == np.sign(seeds))
                if indices is None:
                    lens = ends[x+1]-ends[x]
                    steps = np.cumsum(lens)
                    starts = ends[x]-steps+lens
                    indices = triggers[np.arange(steps[-1])+np.repeat(starts, lens)]
            elif indices is None:
                return val
            scope = ids[indices]
            signs = sig[indices]
            known = val[scope]
            unk = (scope != 0) & (known == 0)
            pending = ~(known*signs == 1).any(axis=1)
            assert not (pending & ~unk.any(axis=1)).any()
            single = pending & (unk.sum(axis=1) == 1)
            candidates = (unk[single]*clauses[indices][single]).sum(axis=1)
            seeds = np.unique(candidates)
            indices = None
    return run


def attempt(n, raw, g, pad, q, guess):
    # This finite instance uses a degree band, a guard and pad guess,
    # then guesses for the residual heavy names in signed index order.
    degree = np.bincount(abs(raw).ravel(), minlength=n+1)
    heavy = np.flatnonzero((degree >= q*q-8) & (degree <= q*q+120))
    assert len(heavy) == 3*q, (len(heavy), heavy[:10])
    a = raw[(raw == g).any(axis=1) & (abs(raw) == pad).any(axis=1)]
    forced = a[(a != g) & (abs(a) != pad)]
    assert len(forced) > 10
    compact, ctr = reduced(n, raw)
    assert min(ctr[1], ctr[2], ctr[3]) >= 1
    run = propagator(n, compact)
    v = run(np.zeros(n+1, dtype=np.int8), np.r_[-g, forced], True)
    unknown = heavy[v[heavy] == 0]
    assert len(unknown) == len(guess), (unknown, guess)
    v = run(v, np.array(guess)*unknown)
    array = np.flatnonzero(v[1:] == 0)+1
    assert len(array)
    print("heavy, unknown, unresolved after guesses", len(heavy), len(unknown), len(array))
    x = run(v.copy(), array[:1])
    y = run(v.copy(), -array[:1])
    assert np.all(x[1:]) and np.all(y[1:])
    return x, y


def unpack(w, n):
    bits = np.unpackbits(np.frombuffer(w.to_bytes((n+7)//8, "little"), dtype=np.uint8),
                         bitorder="little")[:n].astype(np.int8)
    return np.r_[0, 2*bits-1]


def physical():
    rng = Random(236)
    q = 36
    rows, n, old, active = dense(q, rng)
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    parts[0][0] = (parts[0][0] & ~6) | 2
    for j, r in enumerate(folded(parts)):
        parts[j][2] ^= bit((2*old+1) & r) ^ int(not j)
    rename, relabel = tap.rename, tap.relabel
    cache = {}
    test = []

    def erase(size, allrows, random):
        # Deliberately hit two active cells, three guard implications,
        # one old pin, a padded equality, a pin and a full XOR.
        first = len(list(tap.group(9)))
        prefix = first+len(rows)
        assert abs(allrows[first+active][0]) == 9+tap.B+3
        erased = {0, 2, 4, first, first+active, first+active+9, prefix+2}
        for off in (0, 1):
            j = prefix+6+4*off
            assert len(set(map(abs, allrows[j]))) == 3
            erased.add(j)
        assert (parts[0][0] >> 1) & 3 in (1, 2)
        perm, raw = rename(size, allrows, random)
        # Apply exactly the original permutation and signs. No other rows change.
        bad = {tuple(sorted(perm[x] if x > 0 else -perm[-x] for x in allrows[j]))
               for j in erased}
        reduced_rows = [row for row in raw if tuple(sorted(row)) not in bad]
        assert len(reduced_rows)+len(erased) == len(raw)
        cache["trial"] = (size, perm, np.array(reduced_rows, dtype=np.int32), len(erased))
        return perm, raw

    def check(v, perm):
        w = relabel(v, perm)
        test.append(w)
        return w

    original = tap.product_gate

    def avoid(t, i, j, cap):
        # The reduced printer otherwise pads a gate with its other operand,
        # because it puts the field bits at positions 1 and 2.
        if 1 <= i < j <= 6:
            yield (-i, -j, t)
            for x in (i, j):
                yield (-t, x, cap)
                yield (-t, x, -cap)
        else:
            yield from original(t, i, j, cap)

    with patch.object(tap, "product_gate", avoid), patch.object(
            tap, "generator", admissible), patch.object(
            tap, "rename", erase), patch.object(tap, "relabel", check):
        signed_pair(rows, n, old, parts, 1)
    size, perm, actual, loss = cache["trial"]
    true = [unpack(w, size) for w in test]
    # The harness evaluates the correct guess branch. On that branch the
    # attempt sees two signed bits, not their locations or the full word.
    keys = sorted(abs(perm[9+tap.B+2*q+i]) for i in [0, 9])
    guess = [int(true[0][i]) for i in keys]
    x, y = attempt(size, actual, perm[9], abs(perm[1]), q, guess)
    assert any(np.array_equal(x, a) and np.array_equal(y, b) for a, b in permutations(true))
    d = (x != y)
    mask = np.random.default_rng(72).integers(2, size=size+1)
    mask[np.flatnonzero(d)[0]] ^= 1 ^ (mask @ d & 1)
    assert mask @ (true[0] != true[1]) % 2 == 1
    print("deliberate deletions, guesses, exact lifted words, correct cut", loss, guess, 2, 1)


if __name__ == "__main__":
    hashes(transcripts())
    tail()
    hole_check()
    if "--print" in argv:
        physical()
