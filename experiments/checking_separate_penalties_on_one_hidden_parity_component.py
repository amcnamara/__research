"""Two obstructions on one registered input class, plus a direct comparison.

Python 3, NumPy and dependencies of the recovered-graph reader.
The full guard replay starts at the old checks (scrambled). The smaller
operator replay uses the actual compressed conflict graph. Neither builds
the much larger site-level switch print.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, sqrt
from random import Random

import numpy as np

from guarding_each_old_clause_against_a_certified_key import Grid, Print, formal_check
from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, canon, parity, public_graph, tables,
)
from recovering_a_witness_from_an_unsigned_public_duration import parity_gate


def support(x):
    while x:
        yield x & -x
        x &= x-1


def basis(columns):
    rows = {}
    for x in columns:
        while x:
            top = x & -x
            if top not in rows:
                rows[top] = x
                break
            x ^= rows[top]
    return rows


def system(n, count, rng):
    """Name zero is the shared bit. Choose triples orthogonal to a dense word."""
    col = (1 << (n//2))-1
    triples = [sum(1 << i for i in t) for t in combinations(range(n), 3)
               if not parity(sum(1 << i for i in t) & col)]
    while True:
        checks = rng.sample(triples, count)
        if len(basis(checks)) == n-1:
            return checks, col


def old_rows(triples, last):
    for t in triples:
        bits = [3 if i == 1 else last+i.bit_length()-1 for i in support(t)]
        yield from parity_gate(bits, 0, max(bits))


def decode(n, rows, pins):
    """From a shuffled decompilation. Detect 4-row parities. Try both
    values of a bridge, close binary subclauses and check the whole input.
    """
    seen = defaultdict(set)
    clauses = []
    for row in rows:
        scope = sum(1 << (abs(x)-1) for x in row)
        bad = sum(1 << (abs(x)-1) for x in row if x < 0)
        assert scope.bit_count() == 3
        seen[scope].add(bad)
        clauses.append((scope, bad))
    hard, bounds = [], set()
    left = right = 0
    for m, patterns in seen.items():
        if len(patterns) == 4 and len({parity(t) for t in patterns}) == 1:
            hard.append((m, 1 ^ parity(min(patterns))))
            right |= m
        else:
            left |= m
        for z in patterns:
            for j in support(m):
                if z ^ j in patterns:
                    bounds.add((m ^ j, z & ~j))
    bridge = left & right
    assert bridge.bit_count() == 1
    answers = []
    for val in (0, 1):
        known, x = bridge, val*bridge
        for mask, a in pins:
            known |= mask
            x |= a*mask
        todo = set(bounds)
        while True:
            new = False
            for s, b in list(todo):
                if s & known & (x ^ b):
                    todo.remove((s, b))
                elif (s & ~known).bit_count() == 1:
                    p = s & ~known
                    known |= p
                    x |= p & ~b
                    new = True
            for scope, bad in clauses:
                if not scope & known & (x ^ bad) and (scope & ~known).bit_count() == 1:
                    p = scope & ~known
                    known |= p
                    x |= p & ~bad
                    new = True
            if not new:
                break
        # Finish the equality rows by ordinary binary elimination.
        cols = [m << 1 | a for m, a in hard]
        cols += [p << 1 | int(bool(x & p)) for p in support(known)]
        lin = {}
        for row in cols:
            while row > 1:
                b = 1 << (row.bit_length()-1)
                if b not in lin:
                    lin[b] = row
                    break
                row ^= lin[b]
        if len(lin) == n:
            v = 1
            for b, row in sorted(lin.items()):
                if parity(v & row):
                    v |= b
            if all((v >> 1) & s != b for s, b in clauses) and all(
                    parity((v >> 1) & m) == a for m, a in pins):
                answers.append(v >> 1)
    return answers, len(hard)


def actual():
    rng = Random(61523)
    p = Print(3, [(1, 2, 3)], Grid.build(3))
    assert p.real(0) is None
    triples, colors = system(48, 300, rng)
    n = p.n+47
    rows = list(set(map(canon, p.rows+list(old_rows(triples, p.n)))))
    t = p.real(4) | ((colors >> 1) << p.n)
    assert all(any((t >> (abs(x)-1) & 1) == (x > 0) for x in row) for row in rows)
    for _ in range(6):
        names = list(range(1, n+1))
        rng.shuffle(names)
        names = [a*rng.choice((-1, 1)) for a in names]
        rotated = [tuple(names[abs(x)-1]*(1 if x > 0 else -1) for x in row)
                   for row in rows]
        rng.shuffle(rotated)
        altered = sum(1 << (abs(a)-1) for i, a in enumerate(names)
                      if (t >> i & 1) ^ (a < 0))
        recovered, count = decode(n, rotated, [(1 << (abs(a)-1), a < 0) for a in names[:2]])
        assert recovered == [altered] and count == len(triples)
    for _ in range(32):
        # At the false bridge value, all color variables are zero.
        f = p.substitute(0, p.active(rng))
        assert formal_check(p, 0, f) == 1 and f[1:4] == [0, 0, 0]
    print("joint old bits, proper clauses, parity triples, renamings, substitutions",
          n, len(rows), len(triples), 6, 32)


def diag(n):
    return np.array([1/sqrt((n+1)*comb(n, s.bit_count())) for s in range(1 << n)])


def recurrence():
    # Small literal joint system. With old pins on 1 and 2 the single
    # crossing clause forces 3. Test all four atom terms,
    # then stress the comparison with a noncommuting left block.
    rng = Random(4477)
    n = 6
    triples, color = system(n, 9, rng)
    source = [(1, 2, 3)]+list(old_rows(triples, 3))
    g, records = public_graph(tables(n+2, source, (2, 4)), rng)
    reader = Reader(g)
    candidates = [s for s in range(1 << reader.n) if reader.accepts(s)]
    x, = candidates
    assert len(reader.read(x)) == n+2+len(source)+2
    # Compare on the same inferred coordinates. Undo shifts only for auditing.
    back = [(records[a][1] >> 1, records[a][2] >> 1) for a, _ in reader.unary]
    target = sum(bit for i, (bit, t) in enumerate(back) if (x >> i & 1) ^ bool(t))
    assert target == color << 2
    terms = set()
    for m, b in reader.clauses:
        mm = sum(p for i, (p, t) in enumerate(back) if m >> i & 1)
        bb = sum(p for i, (p, t) in enumerate(back) if m >> i & 1 and
                 bool(b >> i & 1) != bool(t))
        terms.add((mm, bb))
    pins = [(m, b) for m, b in reader.equations]
    assert len(terms) == len(source) and len(pins) == 2
    assert {back[m.bit_length()-1][0] for m, b in pins} == {1, 2}
    assert all(b == bool(back[m.bit_length()-1][1]) for m, b in pins)
    length = 1 << (n+2)
    idx = np.arange(length)
    diff = idx[:, None] ^ idx[None, :]
    signs = np.array([1-2*parity(i) for i in idx])
    d_y = diag(n-1)
    d = np.kron(d_y, np.kron([1/sqrt(2)]*2, diag(2)))
    l = np.zeros((length, length))
    missing = None
    for m, b in sorted(terms)+[(1, 1), (2, 2)]:
        shift = signs[diff & b]*(diff & m == diff)/(1 << m.bit_count())
        gram = (shift*d/d[:, None]) @ (shift*d/d[:, None]).T
        l += gram
        if m >> 3 and missing is None:
            missing = gram
    # One Gram block for each whole parity, including moves at the bridge.
    from_left = 8
    beta = np.zeros((length//from_left,)*2)
    compare = np.zeros_like(l)
    for check in triples:
        m = check << 2
        for i in range(length):
            r = sum(d[i ^ j]**2 for j in range(length) if j & m == j)/16
            compare[i, i] += r/d[i]**2
            compare[i, i ^ m] -= r/(d[i]*d[i ^ m])
            if not i % from_left:
                beta[i >> 3, i >> 3] += r/d[i]**2
                beta[i >> 3, (i ^ m) >> 3] -= r/(d[i]*d[i ^ m])
    local = l-compare
    one = local[:8, :8]
    assert np.max(abs(local-np.kron(np.eye(len(beta)), one))) < 2.e-13
    assert np.linalg.eigvalsh(one).min() >= -1.e-13
    cross = compare[:8, 8:].max()
    assert cross <= 0
    scale = np.max(np.sum(abs(l), axis=1))+1
    walk = np.eye(length)-l/scale
    chain = np.eye(len(beta))-beta/scale
    assert chain.min() >= 0 and np.max(abs(chain@d_y-d_y)) < 1.e-13
    assert np.linalg.norm(one@np.roll(np.eye(8), 4, axis=0)
                          -np.roll(np.eye(8), 4, axis=0)@one) < 2.e-13
    # The bridge is flat. Compare to a changed local diagonal as an
    # algebraic stress without using its extra cost in the genuine run.
    spectator = np.diag([0]*4+[.21]*4)
    changed = np.kron(np.eye(len(beta)), spectator)
    comm = np.linalg.norm(changed@compare-compare@changed)
    assert comm > .01
    error = np.linalg.norm(missing[(diff >> 3 != 0)
                                   & ~np.isin(diff, [v << 2 for v in triples])])
    assert error > .01
    print("small rows, rank, changed commutator and leakage after one deletion",
          len(terms), len(basis(triples)), round(float(comm), 8), round(float(error), 8))
    solution = signs[idx & target]/sqrt(length)
    for a in (0, 1):
        real = walk-a*changed/scale
        for k in (1, 7, 64, 4096):
            u = np.linalg.matrix_power(real, k)[:, 0]
            v = np.linalg.matrix_power(chain, k)[:, 0]
            assert (np.linalg.norm(u.reshape(-1, from_left), axis=1) <= v+1.e-12).all()
            assert np.all(v <= d_y/d_y[0]+1.e-12)
            if not a:
                print("clean repetitions, survival and true hit",
                      k, round(float(u@u), 9), round(float((u@solution)**2), 9))


def separate():
    # The eight-site obstruction for the summed operator now has a short
    # correction. Partition the telescoping mass among the local checks.
    from pricing_the_walsh_path_to_the_public_switch_word import system as stars, fourier
    n = 8
    moves, source = stars(2, 0)
    clauses = [(sum(1 << (abs(j)-1) for j in c), sum(1 << (abs(j)-1) for j in c if j < 0))
               for c in source]
    d = diag(n)
    q = len(d)
    e = np.eye(q)[0]
    idx = np.arange(q)
    target = e-d[0]*d
    val = q*fourier(d*target)
    rows = np.zeros((len(source), q))
    for x in idx[1:]:
        for i in range(n):
            if x >> i & 1:
                local = {i, *moves[i], *(k for j in moves[i] for k in moves[j])}
                mask = sum(1 << j for j in local)
                c = next(j for j, (m, z) in enumerate(clauses)
                         if m & ~mask == 0 and m & x == z)
                rows[c, x] += val[x]/int(x).bit_count()
    acc = np.zeros(q)
    norm = np.float64(0)
    gram = np.zeros((q, q))
    for t, (m, z) in zip(rows, clauses, strict=True):
        correction = fourier(t)/d
        norm += correction @ correction
        a = fourier((idx & m == z).astype(float))[idx[:, None] ^ idx[None, :]]
        g = a*d/d[:, None]
        acc += g @ correction
        gram += g @ g.T
    assert np.linalg.norm(acc-target) < 1.e-12
    scale = np.max(np.sum(abs(gram), axis=1))+1
    k = int(4*scale*norm/(d[0]*d.sum()/sqrt(q))**2)+1
    b = np.linalg.matrix_power(np.eye(q)-gram/scale, k)[:, 0]
    pred = d[0]*d.sum()/sqrt(q)
    assert b.sum()/sqrt(q) >= pred/2
    print("separate correction norm, clock, clean hit and projection hit",
          round(sqrt(norm), 9), k, round(float(b.sum()**2/q), 9), round(pred**2, 9))


def sphere():
    # Finite illustration of path volume, with no asymptotic estimate used.
    # A basis has no relations. Removing the bridge still gives n−1
    # independent projections since the dense null direction contains it.
    rng = Random(737)
    for n in (48, 128, 256):
        triples, color = system(n, 6*n, rng)
        pivots = []
        rows = {}
        for t in triples:
            v = t >> 1
            while v:
                top = v & -v
                if top not in rows:
                    rows[top] = v
                    pivots.append(t >> 1)
                    break
                v ^= rows[top]
        assert len(pivots) == n-1 and all(not parity(t & color) for t in triples)
        for length in (1, 2, 3):
            freq = Counter()
            for path in combinations(pivots, length):
                x = 0
                for v in path:
                    x ^= v
                freq[x.bit_count()] += 1
            weight = sum(c/comb(n-1, k) for k, c in freq.items())
            print("bulk bits, distance, shell size, relative mass",
                  n-1, length, sum(freq.values()), round(weight, 10))


if __name__ == "__main__":
    actual()
    recurrence()
    separate()
    sphere()
