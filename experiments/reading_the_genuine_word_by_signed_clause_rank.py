"""Read a signed old word by moving clause-parity errors along trees.

The finder sees the signed old clauses only. It uses four-clause blocks, then
a regular linear pivot in the dual coefficient formula, with a bounded search
for field weights. The address test uses the generator's own print map.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from lifting_a_hidden_flat_in_the_address_sign_test import (
    dot, linear, span, support,
)
from pricing_a_genuine_address_by_public_quadratic_derivatives import (
    address, early, late, source,
)
from recovering_a_genuine_address_by_cancelling_choices import Series, total


def literal(i):
    return (1 << abs(i)) | (i < 0)


def label(i):
    return 1 << (2*(abs(i)-1)+(i < 0))


def holds(rows, x):
    return all(any(early.bit(x, i) for i in row) for row in rows)


def inspect(n, clauses, x):
    """Independently check the rank argument at a verified word."""
    pivots, deps = {}, {}
    for c in clauses:
        true = tuple(i for i in c if early.bit(x, i))
        if len(true) == 1:
            pivots[true[0]] = c
    assert len(pivots) == n
    edges = {abs(i): set(abs(j) for j in c if j != i) for i, c in pivots.items()}
    for c in clauses:
        r = set(c)
        for i in c:
            if early.bit(x, i):
                r.symmetric_difference_update(pivots[i])
        assert len(r) <= 6 and all(not early.bit(x, j) for j in r)
        deps[c] = total(label(j) for j in r)
    core = {1+j//2 for v in deps.values() for j in support(v)}
    k = len(span(total(label(j) for j in c) for c in clauses)) - n
    assert len(span(deps.values())) == k and len(core) <= 6*k
    reached = set(core)
    while len(reached) < n:
        u = next(v for v in edges if v not in reached and edges[v] <= reached)
        reached.add(u)
    return k, len(core), sum(sum(early.bit(x, i) for i in c) == 2 for c in clauses)


def blocks(clauses):
    """All K4 sets, then a greedy row-disjoint selection."""
    result = []
    for q in combinations(range(len(clauses)), 4):
        shared = [set(clauses[i]) & set(clauses[j]) for i, j in combinations(q, 2)]
        if all(len(t) == 1 for t in shared):
            names = [next(iter(t)) for t in shared]
            if len(set(names)) == 6:
                result.append((q, names))
    used = set()
    selected = []
    for q, names in result:
        if used.isdisjoint(q):
            selected.append(names)
            used.update(q)
    return selected, [c for i, c in enumerate(clauses) if i not in used], len(result)


EDGES = list(combinations(range(4), 2))
PAIR = [(1 << a) ^ (1 << b) for a, b in EDGES]
TREES = [ids for ids in combinations(range(6), 3)
         if len(span(PAIR[i] for i in ids)) == 3]


def cover(names, tree):
    out = []
    for i in tree:
        cut = next(u for u in range(8) if all(dot(u, PAIR[j]) == (i == j)
                                                for j in tree))
        form = total(literal(name) for e, name in enumerate(names)
                     if dot(cut, PAIR[e])) ^ (cut.bit_count() & 1)
        out.append([form ^ 1, literal(names[i])])
    return out


def check_trees():
    assert len(TREES) == 16
    tests = [cover(list(range(1, 7)), t) for t in TREES]
    cnt = Counter()
    for w in range(64):
        ok = all(any(w >> i & 1 for i, e in enumerate(EDGES) if j in e)
                 for j in range(4))
        hits = sum(all(any(dot(f, 2*w+1) for f in row) for row in test)
                   for test in tests)
        assert bool(hits) == ok
        if not (linear(PAIR, w) ^ 15):
            assert hits == 16
        cnt[hits] += 1
    print("tree hits", sorted(cnt.items()))


def overlap(extra):
    """All triangle rows of K5, optionally deleting the last edge."""
    edges = list(combinations(range(5), 2))
    if not extra:
        edges.pop()
    triples = [u for u in combinations(range(5), 3)
               if all(e in edges for e in combinations(u, 2))]
    incidence = [sum(1 << j for j, t in enumerate(triples) if set(e) <= set(t))
                 for e in edges]
    goal = (1 << len(triples))-1
    good = 0
    misses = []
    for w in range(1 << len(edges)):
        selected = [incidence[i] for i in support(w)]
        if all(any(v >> j & 1 for v in selected) for j in range(len(triples))):
            good += 1
            if len(span(selected+[goal])) > len(span(selected)):
                unused = [e for i, e in enumerate(edges) if not w >> i & 1]
                assert all(sum(j in e for e in unused) == 2 for j in range(5))
                misses.append(w)
    print("overlap", len(edges), len(span(incidence)), good, misses)
    assert len(misses) == (12 if extra else 6)


def row_basis(ring, forms, n):
    """Return independent row indices and a pivot inverse if available."""
    base = {}
    for i, f in enumerate(forms):
        row = f[1:]
        for k, (_, u) in base.items():
            row = ring.add(row, ring.scale(u, row[k]))
        where = next((j for j, v in enumerate(row) if v), None)
        if where is not None:
            base[where] = (i, ring.scale(row, ring.field.inverse[row[where]]))
    if len(base) < n:
        return None
    chosen = [i for i, u in base.values()]
    ordered = [forms[i] for i in chosen + [j for j in range(len(forms)) if j not in chosen]]
    mat = [list(u) + [int(i == j) for j in range(n)]
           for i, u in enumerate(zip(*(v[1:] for v in ordered[:n])))]
    for j in range(n):
        h = next(h for h in range(j, n) if mat[h][j])
        mat[j], mat[h] = mat[h], mat[j]
        mat[j] = ring.scale(mat[j], ring.field.inverse[mat[j][j]])
        for i in range(n):
            if i != j:
                mat[i] = ring.add(mat[i], ring.scale(mat[j], mat[i][j]))
    return ordered, [v[n:] for v in mat]


def aggregate(ring, ordered, inv):
    """Boolean sum of products, via the ordinary series before squaring out."""
    n, m = len(inv), len(ordered)
    assert m == n+ring.k
    cols = [[(j, v) for j, v in enumerate(col) if v] for col in zip(*ordered)]

    def coefficient(subset):
        x = [ring.zero[:] for _ in range(m)]
        for j in support(subset):
            x[n+j][1] = 1

        def factor(col):
            out = ring.one
            for j, a in col:
                out = ring.mul(out, ring.add(ring.one, ring.scale(x[j], a)))
            return out

        for d in range(1, ring.k+1):
            err = [factor(col)[d] for col in cols[1:]]
            for j, u in enumerate(inv):
                x[j][d] = total(ring.times(a, b) for a, b in zip(err, u))
        jac = [[ring.zero for _ in range(n)] for _ in range(n)]
        for i, col in enumerate(cols[1:]):
            for j, a in col:
                if j < n:
                    jac[i][j] = ring.scale(ring.inv(ring.add(ring.one, ring.scale(x[j], a))), a)
        return ring.mul(factor(cols[0]), ring.det(jac))[ring.k]

    return total(coefficient(s) for s in range(1 << ring.k))

def read(n, clauses, rng):
    selected, rest, count = blocks(clauses)
    d = 3*len(selected) + len(rest) - n
    print("K4", count, "disjoint", len(selected), "residual", len(rest),
          "cost exponent", d, flush=True)
    if d < 0 or d > 7:
        return None
    ring = Series(max(n, 10), d)
    extra = Series(max(n, 10), d+1)
    for attempt in range(12):
        tests = [[literal(i) for i in row] for row in rest]
        for names in selected:
            tests.extend(cover(names, rng.choice(TREES)))
        forms = []
        for row in tests:
            for _ in range(12):
                weights = [rng.randrange(ring.field.q) for _ in row]
                if len(span(weights)) == len(row):
                    break
            else:
                return None
            forms.append([total(a for a, v in zip(weights, row) if v >> j & 1)
                          for j in range(n+1)])
        piv = row_basis(ring, forms, n)
        if piv is None:
            continue
        ordered, inv = piv
        z = aggregate(ring, ordered, inv)
        if not z:
            continue
        answer = 0
        width = ring.field.degree
        for j in range(0, n, width):
            marker = [0]+[1 << (i-j) if j <= i < j+width else 0 for i in range(n)]
            part = aggregate(extra, ordered+[marker], inv)
            answer |= ring.times(part, ring.field.inverse[z]) << j
        print("trial", attempt+1, "field", ring.field.q, "mass", z, flush=True)
        if answer < 1 << n and holds(clauses, answer):
            return answer
    return None


def old(layers):
    rows = [(-1, 2, -3), (-1, -4, 5), (2, -4, 6), (-3, 5, 6),
            (1, 5, -6), (-2, 4, -6), (1, -2, 3), (-2, -3, 6),
            (1, 2, 6), (1, -5, -6), (-1, 3, -5), (-1, 4, 5)]
    n = 6
    for j in range(layers):
        a, b, c = n-2, n-1, n
        rows.extend([(n+1, -a, -b), (n+2, -b, -c), (n+3, -a, -c),
                     (n+1, n+2, n+3)])
        n += 3
    rng = Random(517)
    names = [j * rng.choice([-1, 1]) for j in range(1, n+1)]
    rng.shuffle(names)
    rng.shuffle(rows)
    return n, [tuple(names[abs(i)-1]*(1 if i > 0 else -1) for i in row) for row in rows]


def control():
    n, clauses = old(3)
    word = read(n, clauses, Random(92))
    assert word is not None
    hits = [x for x in range(1 << n) if holds(clauses, x)]
    assert hits == [word]
    print("old", n, len(clauses), "rank excess, affected, even",
          inspect(n, clauses, word), "word", word, flush=True)
    return n, clauses, word


def signed():
    n, clauses, word = control()
    rng = Random(689)
    masks = [[rng.getrandbits(n+1) for _ in range(5)] for _ in range(5)]
    guess = address(word, [linear(rows, 31) for rows in masks])
    pad = 1 << (250+26*n).bit_length()
    rows, truth, z, length = source(n, word, [], [], masks, pad)
    start = 8+early.B
    rows.extend(tuple(i+start if i > 0 else i-start for i in c) for c in clauses)
    assert z == guess and length <= pad
    with patch.object(late, "PAD", pad):
        f, true = next(p for seed in range(400, 500)
                       if (p := late.circuit(seed, source=lambda: (rows, truth, z, length))))
    size, body = f.full()
    perm, printed = late.rename(size, body, Random(915))
    del body
    x, y = [late.relabel(w, perm) for w in f.pair(true)]
    assert late.satisfied(printed, x, y)
    loops = [abs(perm[f.tags[i, i]]) for i in range(8)]
    diffs = [late.chord(late.high(late.H, root)) for root in late.X]
    bits = late.packed(x ^ y, loops)
    assert bits == diffs[guess & 7]
    parities = [a for a in range(256) if dot(a, diffs[guess & 7])]

    def score(w):
        return Fraction(sum(dot(a, w) for a in parities), len(parities))

    matched = sum(score(diffs[i & 7]) for i in range(32))/32
    assert matched == Fraction(9, 16) and score(bits) == 1
    print("names", size, "proper ternaries", len(printed), "predicted", guess,
          "real", score(bits), "fresh", matched)


if __name__ == "__main__":
    check_trees()
    overlap(False)
    overlap(True)
    signed()
