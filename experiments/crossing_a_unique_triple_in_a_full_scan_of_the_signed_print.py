"""One planted triple, two runs, a common shuffle and a full pair.

Old scopes are decoded by their multiplicity. The optional late replay
feeds only renamed signed clauses to that decoder. Finite models check
the calculation. They do not calibrate the asymptotic lower bound.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random
from sys import argv
from unittest.mock import patch

import numpy as np

from inspecting_the_last_unknown_clauses_on_a_signed_address import (
    admissible, bit, folded, pin, propagator, reduced, signed_pair, tap, unpack)


def make_block(q, rng):
    # 3q flags, q copies and 2q dummy flags, 3(q+1) state positions.
    size = q**3
    pair = [(0, 0), (0, 0), (1, 0), (0, 1)]
    cells = [rng.choice(pair) for _ in range(size)]
    cells[rng.randrange(size)] = (1, 1)
    return cells


def source(q, blocks):
    runs = [[], []]
    rest, word = [], 0
    stride = 9*q + 7
    for h, cells in enumerate(blocks):
        p = stride*h
        base = 4 + p
        for i in range(4):
            rest.extend(pin(p+i, 0, p+(i+1) % 4, p+(i+2) % 4))

        def v(i):
            return 1 << (base+i)

        winner, = [i for i, pair in enumerate(cells) if all(pair)]
        for row, j in enumerate((winner//q**2, winner//q % q, winner % q)):
            word |= v(row*q+j)
            if row == 2:
                word |= v(3*q+j)
            s = 6*q+row*(q+1)
            rest.extend(pin(base+s, 0, p, p+1))
            rest.extend(pin(base+s+q, 1, p, p+1))
            for t in range(q):
                x, y, z = v(s+t), v(row*q+t), v(s+t+1)
                if t >= j:
                    word |= z
                for a, b, c in product(range(2), repeat=3):
                    if a+b != c:
                        rest.append((x | y | z, a*x | b*y | c*z))
        for j in range(q):
            z, w = v(2*q+j), v(3*q+j)
            rest.extend(((1 << p) | z | w, t | pad) for t in [z, w] for pad in [0, 1 << p])
            for side in range(2):
                rest.extend(pin(base+(4+side)*q+j, 0, p, p+1))
        for (i, j, t), pair in zip(product(range(q), repeat=3), cells, strict=True):
            for side in range(2):
                entry = v(i) | v(q+j) | v((2+side+2*pair[side])*q+t)
                runs[side].append((entry, entry))
    rows = runs[0]+runs[1]+rest
    assert len(set(rows)) == len(rows)
    assert all(mask.bit_count() == 3 and word & mask != fail for mask, fail in rows)
    return rows, stride*len(blocks), word


def triples(rows):
    return [tuple((i+1)*(-1 if f >> i & 1 else 1)
                  for i in range(m.bit_length()) if m >> i & 1) for m, f in rows]


def compress(rows, threshold):
    # Represent processed high-degree clauses by one signed bitset per
    # connected component. The Python lists here also log each old row
    # for the exact equality test, outside the space estimate.
    degree = Counter()
    parent, low, component = {}, [], {}
    budget = 0
    peak = 0
    for row in rows:
        names = list(map(abs, row))
        degree.update(names)
        if min(degree[i] for i in names) <= threshold:
            low.append(row)
            continue
        roots = set()
        for x in names:
            if x not in parent:
                parent[x] = x
                component[x] = ([x], 0)
                budget += 8
            roots.add(parent[x])
        root = min(roots)
        ids, mask = component[root]
        if len(roots) > 1:
            merged = []
            data = []
            for r in roots:
                orig, code = component.pop(r)
                budget -= 8*len(orig)**3
                merged += orig
                data.append((orig, code))
            ids = merged
            mask = 0
            for t in ids:
                parent[t] = root
            budget += 8*len(ids)**3
            for orig, code in data:
                for old in emit(orig, code):
                    mask |= 1 << rank(ids, old)
        peak = max(peak, budget)
        off = 1 << rank(ids, row)
        assert not (mask & off)
        component[root] = (ids, mask | off)
    assert len(low) <= threshold*len(degree)
    result = low + [row for ids, mask in component.values() for row in emit(ids, mask)]
    canon = lambda data: Counter(tuple(sorted(v, key=abs)) for v in data)
    assert canon(result) == canon(rows)
    return len(low), peak, result


def rank(ids, row):
    idx = 0
    for x in sorted(row, key=abs):
        idx = 2*len(ids)*idx + 2*ids.index(abs(x)) + int(x < 0)
    return idx


def emit(ids, code):
    data = np.frombuffer(code.to_bytes((code.bit_length()+7)//8, 'little'), dtype=np.uint8)
    for off in np.flatnonzero(np.unpackbits(data, bitorder='little')):
        idx = int(off)
        rg = []
        for _ in range(3):
            idx, p = divmod(idx, 2*len(ids))
            rg.append(ids[p//2] * (1-2*(p % 2)))
        yield tuple(reversed(rg))


def identify(raw):
    # A scope of five leaves three assignments. Its three minority
    # values give the literals in the underlying exactly-one condition.
    ids = abs(raw)
    sorted_rows = np.take_along_axis(raw, ids.argsort(axis=1), axis=1)
    a, b, c = abs(sorted_rows.T).astype(np.int64)
    base = int(ids.max())+1
    keys = (a*base+b)*base+c
    perm = keys.argsort()
    starts = np.r_[0, np.flatnonzero(np.diff(keys[perm]))+1, len(perm)]
    count = np.diff(starts)
    assert count.max() == 5
    touched, forced, alias = Counter(), set(), {}
    for st in starts[:-1][count == 5]:
        t = sorted_rows[perm[st:st+5]]
        # Positive clause literals forbid zero. The complement of the
        # forbidden set contains one more occurrence of the other bit.
        minority = -np.sign(t.sum(axis=0))
        for i, x in enumerate(abs(t[0])):
            touched[int(x)] += 1
            alias[int(x)] = int(minority[i])*int(x)
    quart = sorted_rows[perm[starts[:-1][count == 4, None]+np.arange(4)]]
    total = np.sign(quart).sum(axis=1)
    forced.update(map(int, abs(quart[:, 0])[abs(total) == 4]))
    primary = {i: alias[i] for i, m in touched.items() if m == 1 and i not in forced}
    signed = {x: x for x in primary}
    for quartet in quart[np.isin(abs(quart[:, 0]), list(primary)).any(axis=1)]:
        for i, x in enumerate(abs(quartet[0])):
            if x not in primary:
                continue
            for j, y in enumerate(abs(quartet[0])):
                if i == j:
                    continue
                t = np.sign(quartet[:, i])*np.sign(quartet[:, j])
                if abs(t.sum()) == 4:
                    signed[int(y)] = -int(t[0])*int(x)
    covered = set()
    for row in sorted_rows[perm[starts[:-1][count == 1]]]:
        if all(abs(int(i)) in signed for i in row):
            triple = tuple(signed[abs(int(i))] * (1 if i < 0 else -1) for i in row)
            assert all(v in primary.values() for v in triple)
            covered.add(frozenset(triple))
    adj = defaultdict(set)
    for e in covered:
        for i in e:
            adj[i].update(e - {i})
    assert set(adj) == set(primary.values())
    live = set()
    while adj:
        u = next(iter(adj))
        v = next(iter(adj[u]))
        w = next(iter(adj[u] & adj[v]))
        groups = [adj[p] & adj[r] for p, r in [(u,v), (u,w), (v,w)]]
        gap, = [tr for tr in product(*groups) if frozenset(tr) not in covered]
        live.update(gap)
        for g in groups:
            for i in g:
                del adj[i]
    seeds = [i if i in live else -i for i in primary.values()]
    stripped = raw[perm[np.repeat(count != 5, count)]]
    return seeds, stripped, sorted_rows[perm[np.repeat(count == 5, count)]]

def decoding():
    rng = Random(129)
    for q in [2, 5, 9, 13]:
        blocks = [make_block(q, rng) for _ in range(3)]
        rows, n, w = source(q, blocks)
        perm, raw = tap.rename(n, triples(rows), rng)
        low, peak, recovered = compress(raw, 2*q+10)
        assert peak <= 8*3*(6*q+4)**3
        seeds, _, _ = identify(np.asarray(recovered, dtype=np.int32))
        val = tap.relabel(w, perm)
        assert len(seeds) == 9*q and all(tap.bit(val, i) for i in seeds)
        print("q, old rows, low list, peak bitmap bits, flags",
              q, len(rows), low, peak, len(seeds))


def crossing():
    # Three entries. The fair split is on the physical slots before
    # reversal. Conditional on the chosen colors, output and a
    # straddling plant, the two outside letters have the same null law.
    null = [(0, 0), (0, 0), (0, 1), (1, 0)]
    choices = 3
    seen, wins, active_sizes = 0, 0, Counter()
    for colors in product(range(4), repeat=choices):
        keep = [i for i, c in enumerate(colors) if c in (1, 2)]
        cnt = Counter()
        for p in range(choices):
            for rest in product(null, repeat=choices-1):
                x = rest[:p] + ((1, 1),) + rest[p:]
                seen += 1
                if p in keep:
                    wins += 1
                    active_sizes[len(keep)] += 1
                    pairs = tuple(x[i][::(1 if colors[i] == 1 else -1)] for i in keep)
                    cnt[pairs] += 1
        expected = Counter()
        for p in range(len(keep)):
            for rest in product(null, repeat=len(keep)-1):
                expected[rest[:p]+((1,1),)+rest[p:]] += 4**(choices-len(keep))
        assert cnt == expected
    assert seen == 2*wins
    assert [4*active_sizes[i] for i in range(1,4)] == [wins,2*wins,wins]
    print('active color masses', sorted(active_sizes.items()))
    # Two rounds, then an output. Fix the input tag and active parties,
    # but average over the remaining private bits. Omitting those party
    # labels need not give a product.
    def tx(A, B, t):
        a = int((A & 6) == 6 or bool(A & t))
        b = int((B & 3) == 3 or bool(B & (t ^ (1 << a))))
        z = bit(A & (t ^ (3 if b else 5)))
        return a, b, z
    def diff(tag, i, d):
        vals = []
        options = [null if d < 0 else ([(0,0), (1,0)] if d >> j & 1 else [(0,0), (0,1)])
                   for j in range(3) if i != j]
        for ab in product(range(2), repeat=2):
            ctr = Counter()
            for rest in product(*options):
                pair = rest[:i]+(ab,)+rest[i:]
                a, b = (sum(row[j] << k for k, row in enumerate(pair)) for j in [0, 1])
                ctr[tx(a,b,tag)] += 1
            vals.append(ctr)
        p, u, v, q = vals
        return sum(abs(p[x]*q[x]-u[x]*v[x]) for x in set().union(*vals))
    fixed = [diff(t,i,d) for t in range(8) for i in range(3) for d in range(8)]
    mixed = [diff(t,i,-1) for t in range(8) for i in range(3)]
    assert max(fixed) == 0 and max(mixed) > 0
    print("split outcomes, active, fixed direction checks, mixed failures",
          seen, wins, len(fixed), sum(x > 0 for x in mixed))


def paired_rows():
    # Two independent draws on one old input. Test the second-moment
    # expansion with a choice of one of two offsets made by the caller.
    n = 3
    def sign(x):
        return 1-2*bit(x)
    def raw(j, p, z, u):
        e = int(p > j)
        y = int((z + p + u + j) % 3 == 1)
        return e, 1-2*y
    def expansion(j):
        data = defaultdict(int)
        gap = 0
        for p in range(1 << n):
            for z in [0,1]:
                e, _ = raw(j,p,z,0)
                base = (1, 5)[e]
                _, value = raw(j,p,z,bit(j & base))
                gap += value * sign(z ^ (p & j))
                for b in [0,1]:
                    for u in [0,1]:
                        _, reply = raw(j,p,z,u)
                        data[p ^ (b*base), e, b] += reply*sign(z ^ (u & b))
        return Fraction(gap, 16), data
    bigger = 0
    for j in range(8):
        diff, data = expansion(j)
        groups = Counter()
        for (p, e, b), a in data.items():
            for (r, v, t), c in data.items():
                groups[p ^ r] += a*c
        rhs = Fraction(sum(a*sign(p & j) for p, a in groups.items()), 32**2)
        assert rhs == diff**2
        bigger += (rhs != 0)
    print("two draws on the same eight old choices, nonzero squares", bigger)


def physical():
    rng = Random(1704)
    q = 6
    rows, n, w = source(q, [make_block(q, rng) for _ in range(2)])
    parts = [[rng.getrandbits(n+1) for _ in range(5)] for j in range(5)]
    for j, r in enumerate(folded(parts)):
        parts[j][0] ^= bit((2*w+1) & r) ^ int(not j)
    capture = {}
    reference = []
    rename, relabel, gate = tap.rename, tap.relabel, tap.product_gate

    def keep(size, clauses, random):
        perm, raw = rename(size, clauses, random)
        capture["copy"] = (size, np.asarray(raw, dtype=np.int32), perm)
        return perm, raw

    def watch(value, perm):
        u = relabel(value, perm)
        reference.append(u)
        return u

    def avoid(t, i, j, cap):
        if 1 <= i < j <= 6:
            yield (-i, -j, t)
            for x in (i, j):
                yield (-t, x, cap)
                yield (-t, x, -cap)
        else:
            yield from gate(t, i, j, cap)

    with patch.object(tap, "product_gate", avoid), patch.object(
            tap, "generator", admissible), patch.object(
            tap, "rename", keep), patch.object(tap, "relabel", watch):
        signed_pair(rows, n, w, parts, 1)
    size, raw, perm = capture["copy"]
    seeds, other, five = identify(raw)
    assert len(seeds) == 6*q
    # The harness chooses the right guard trial. The growing argument
    # loops through both values of all names and verifies both words.
    guard = perm[9]
    block = raw[(raw == guard).any(axis=1) & (abs(raw) == abs(perm[1])).any(axis=1)]
    forced = block[(block != guard) & (abs(block) != abs(perm[1]))]
    simplified, _ = reduced(size, other)
    run = propagator(size, np.vstack([simplified, five]))
    start = run(np.zeros(size+1, dtype=np.int8), np.r_[seeds, -guard, forced], True)
    remaining = np.flatnonzero(start[1:] == 0)+1
    assert len(remaining) > 0
    result = [run(start.copy(), s*remaining[:1]) for s in [-1,1]]
    assert all(any(np.array_equal(unpack(w, size), y) for y in result) for w in reference)
    print("recovered signed flags, unresolved cells, verified words", len(seeds),
          len(remaining), len(reference))


if __name__ == "__main__":
    crossing()
    paired_rows()
    decoding()
    if "--print" in argv:
        physical()
