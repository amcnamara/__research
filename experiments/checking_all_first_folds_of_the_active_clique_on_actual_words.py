"""Translate every active primary solution into the inactive truth table."""
from itertools import chain, combinations, product
from collections import Counter
from functools import reduce
from operator import xor

from solving_one_prescribed_translation_on_nested_public_flags import (
    YES, NO, supplied, encode, acquire, public_hull, linear_chart, instance)


def bit(f, x):
    return sum(x & m == m for m in f) % 2


def nonzero(x, level, offset=0):
    if not x:
        return
    if level <= 10:
        while x:
            m = x & -x
            yield offset+m.bit_length()-1
            x ^= m
        return
    length = 1 << (level-1)
    yield from nonzero(x & ((1 << length)-1), level-1, offset)
    yield from nonzero(x >> length, level-1, offset+length)


def truth(n, F):
    # Evaluate a band of equations on all words in parallel. Once
    # sparse, finish individually on every remaining word.
    full = (1 << (1 << n))-1
    plane = {}
    for i in range(n):
        stride = 1 << i
        v = ((1 << stride)-1) << stride
        for j in range(i+1, n):
            v |= v << (1 << j)
        plane[stride] = v

    def mon(t):
        j = t & -t
        if not t:
            return full
        if j == t:
            return plane[t]
        return plane[j] & plane[t-j]
    cur = full
    rows = sorted(F, key=len, reverse=True)
    while rows and cur.bit_count() > 5000:
        cur &= ~reduce(xor, map(mon, rows.pop()), 0)
    return sorted(x for x in nonzero(cur, n) if not any(bit(f, x) for f in rows))


def rank(it):
    b = {}
    for x in it:
        while x:
            i = x.bit_length()
            if i not in b:
                b[i] = x
                break
            x ^= b[i]
    return len(b)


def translations(points, g):
    active = [x for x in points if bit(g, x)]
    inactive = [x for x in points if not bit(g, x)]
    assert inactive and active
    cand = {x ^ active[0] for x in inactive}
    for a in active[1:]:
        cand.intersection_update(x ^ a for x in inactive)
    return active, inactive, cand


def moves(points, n):
    # A nonconstant guard selects a point in an affine basis. Every
    # unmatched point is forced to the zero side of a legal guard.
    from random import Random
    P = set(points)
    pivots = {}
    b = []
    order = list(points)
    Random(61).shuffle(order)

    def add(x, bas):
        while x and x.bit_length() in bas:
            x ^= bas[x.bit_length()]
        if x:
            bas[x.bit_length()] = x
        return bool(x)
    for x in order:
        if add(2*x+1, pivots):
            b.append(x)
    assert len(b) == n+1
    cand = {x ^ y for x in b for y in P if x != y}
    for v in cand:
        seen = {}
        for x in order:
            if x ^ v not in P:
                add(2*x+1, seen)
                if len(seen) == n+1:
                    break
        if not add(v*2, seen):
            continue
        yield v, 1 << (n+1-len(seen))


def static_three(points, n, rows):
    # Every mixed original row is quadratic, and the saturated dimension
    # test below uses products in the Boolean ring without dynamic reuse.
    assert all(max(t.bit_count() for t in row) == 2 for row in rows)
    masks = [1 << i for i in range(n)]
    mon = [sum(J) for k in range(4) for J in combinations(masks, k)]
    slots = {m: 1 << i for i, m in enumerate(mon)}
    allslots = (1 << len(points))-1
    columns = {m: sum(1 << i for i, x in enumerate(points) if x & m) for m in masks}

    def value(m):
        return reduce(lambda w, z: w & z, (columns[k] for k in masks if k & m), allslots)
    profile = []
    for d in (2, 3):
        cols = [m for m in mon if m.bit_count() <= d]
        actual = rank(value(m) for m in cols)
        cert = rank(reduce(xor, (slots[t | u] for t in f), 0) for f in rows
                    for u in ([0] if d == 2 else [0]+masks))
        assert actual+cert == len(cols)
        profile.append((actual, cert))
    return profile


def shifts_by_defect(C):
    # Tuple entries index the choice 0 (none) or 1,2,3 in each triple.
    positions = [(v, b) for j, tr in enumerate(C) for b, v in enumerate(tr, 3*j+1)]
    histogram = Counter()
    best = []
    for pick in product(range(4), repeat=len(C)):
        chosen = {3*j+b for j, b in enumerate(pick) if b}
        last = {}
        bad = []
        for i, (v, b) in enumerate(positions):
            if i % 3 == 0:
                bad.append(pick[i//3] == 0)
            if v in last:
                bad.append(last[v] != (b in chosen))
            last[v] = b in chosen
        k = sum(bad)
        histogram[k] += 1
        best.append((k, 1+sum(1 << b for b in chosen), tuple(i for i, x in enumerate(bad) if x)))
    return histogram, {word: J for k, word, J in best if k == min(histogram)}


def predicted(C, shifts, h, n):
    # Ordered (direction, guard mask, intercept) in the occurrence chart.
    arcs = {(1 << i, 1 << i, 0) for i in range(h, n)}
    arcs.update((v, 1, 0) for v, J in shifts.items() if not J)
    counts = Counter(chain.from_iterable(C))
    for j, tr in enumerate(C):
        block = [1 << (3*j+i+1) for i in range(3)]
        private = [w for w, v in zip(block, tr) if counts[v] == 1]
        for w in private:
            arcs.add((w, 1+sum(block), 1))
            arcs.update((w ^ u, u, 0) for u in private if u != w)
    return arcs


def verify_moves(C, points, n, logical):
    h = 3*len(C)+1
    hist, S = shifts_by_defect(C)
    arcs = predicted(C, S, h, n)
    whole = {logical(x) for x in points}
    for v, g, b in arcs:
        assert (v & g).bit_count() % 2
        assert all(x ^ v in whole for x in whole if ((g & x).bit_count() ^ b) & 1)
    observed = Counter()
    for v, k in moves(points, n):
        observed[logical(v) ^ logical(0)] += k
    assert observed == Counter(v for v, g, b in arcs)
    return hist, S, len(arcs)


def signed(C, sign):
    # Only the normal and raw rows are relevant to the prescribed shift.
    # The other planted coordinates are instrumentation for pricing rivals.
    n, F, _ = supplied(C, 37)
    forms = linear_chart(n, [{1 << i} for i in range(n)], 37)
    rows, _, names = encode(n, F, sign, 37, with_primary=True)
    D, R, expand, _, _ = acquire(rows)
    assert D == n
    L = public_hull(forms, names)
    assert rank(sum(m for m in f if m) for f in L) == n
    points = truth(n, R)
    assert rank(x ^ points[0] for x in points) == n
    active, inactive, S = translations(points, L[0])
    assert not translations(points, L[0] ^ {0})[-1]
    h = 1+3*len(C)

    def logical(x):
        return sum(bit(f, x) << i for i, f in enumerate(L))
    assert {logical(x) for x in active} == {1} | {1 | (1 << i) for i in range(h, n)}
    assert rank(x ^ active[0] for x in active) == n-h
    assert rank(x ^ inactive[0] for x in inactive) == n-1
    hist, best, arc_count = verify_moves(C, points, n, logical)
    profile = static_three(points, n, R)
    assert len(S) == hist[0]
    if C == NO:
        assert len(active) == 13 and len(inactive) == 2304 and arc_count == 12
        assert min(hist) == 1 and {v for v in best.values()} == {(j,) for j in range(n-h)}
    else:
        assert len(active) == 5 and len(inactive) == 60 and arc_count == 9 and len(S) == 3
    tested = set()

    def score(x):
        if x in tested:
            return
        word = expand(x)
        assert all(any(word[abs(k)] == (k > 0) for k in row) for row in rows)
        assert sum(word[k] << i for i, k in enumerate(sorted(map(abs, names)))) == x
        tested.add(x)
    score(active[0])
    score(inactive[0])
    after = []
    for j in range(h, n):
        _, rest, alt = translations(points, L[j])
        assert len(alt) == 1
        shift, = alt
        assert logical(shift) ^ logical(0) == 1 << j
        src, _, target = translations(rest, L[0])
        after.append(len(target))
        if C == NO:
            v, = target
            assert best[logical(v) ^ logical(0)] == (j-h,)
            for x in src:
                score(x ^ v)
    if C == YES:
        assert after == [4, 4, 5, 5]
        for v, x in product(S, active):
            score(x ^ v)
    assert len(tested) == (17 if C == YES else 146)
    print('signed', sign, n, len(rows), 'active, inactive, prescribed, all moves', len(active),
          len(inactive), len(S), arc_count, 'after one check', after, 'rank pairs', profile,
          'scored', len(tested), flush=True)


def small():
    # Distinct, repeated and shared source variables. Include swaps
    # between two private occurrences with opposite legal guards.
    count = total = 0
    for second in combinations(range(1, 7), 3):
        C = ((1, 2, 3), second)
        n, F, _ = instance(C)
        points = truth(n, F)
        total += verify_moves(C, points, n, lambda x: x)[2]
        count += 1
    print('small printed orders, moves', count, total, flush=True)


def doubled():
    C = NO+tuple(tuple(v+4 for v in triple) for triple in NO)
    n, R, _ = instance(C)
    h = 1+3*len(C)
    assert (n, h) == (49, 25)
    hist, best = shifts_by_defect(C)
    assert min(hist) == 2 and len(best) == 144
    # Recompute the intersection on the check simplex with bit sets of
    # zero-c candidates in the literal product of 8 triples. All surviving
    # cells must use the same displacement on the 24 occurrence bits.
    cases = [sum(1 << (3*j+b) for j, b in enumerate(p) if b)
             for p in product(range(4), repeat=8)]
    targets = []
    for i in range(24):
        x = 1 << (h+i)
        gate, = [row for row in R if len(row) > 1 and all(m & x for m in row)]
        targets.append({a for a in cases if not bit(gate, x | a)})
    assert all(not set.intersection(*(y for j, y in enumerate(targets) if j != i))
               for i in range(24))
    tally = Counter()
    for i, j in combinations(range(24), 2):
        common = set.intersection(*(y for k, y in enumerate(targets) if k not in (i, j)))
        assert len(common) == int(i < 12 <= j)
        for a in common:
            assert best[a | 1] == (i, j)
        tally[len(common)] += 1
    assert tally == {1: 144, 0: 132}
    print('two copies, dimensions, choices, histogram', n, len(cases), tally, flush=True)


if __name__ == '__main__':
    small()
    doubled()
    for C in YES, NO:
        for s in (0, 1):
            signed(C, s)
