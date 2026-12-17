"""Test a common choice of signs on several binary right sides.

The working solver sees the signed old clauses only.  Compare its affine
relaxation with all selector determinants on the smallest overlapping
instance.  The placement of the clauses is only used after recovering x.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random
from unittest.mock import patch

from reading_the_genuine_word_by_signed_clause_rank import (
    address, dot, early, holds, inspect, label, late, linear, source, span,
    support, total,
)
from which_triangle_patterns_survive_at_the_genuine_address import force, panel


def old(layers):
    """No literal from any seven-row group occurs again in its own sign."""
    v, w, z = 10, 11, 12
    n = 12
    _, faces, _ = panel(False)
    rows = [tuple(1+j for j in support(c)) for c in faces]
    rows += force(v, w, z)
    rows += [(-j, v, w) for j in range(1, 10) if not (58 >> (j-1) & 1)]
    true_names = [1+j for j in support(58)]
    letters = [list(range(1, 10))]
    for _ in range(layers):
        # Four new edges at vertex zero are pinned by separate
        # negative clauses. No positive edge leaks outside that group.
        edges = [n+i for i in range(1, 10)]
        letters.append(edges)
        rows += [tuple(edges[j] for j in support(c)) for c in faces]
        rows += [(-edges[i], -true_names[i], -true_names[(i+1) % 4])
                 for i in range(4)]
        if len(true_names) == 5:
            rows.append((-true_names[4], -true_names[0], n+10))
            n += 1
        true_names = edges[4:]
        n += 9
    for a, b in zip(true_names, true_names[1:]+true_names[:1]):
        n += 1
        rows.append((-a, -b, n))
    counts = Counter(i for r in rows for i in r)
    for signs in letters:
        assert all(counts[-j] for j in signs)
        assert [counts[j] for j in signs] == [3, 3, 2, 2, 3, 2, 2, 2, 2]
    g = Random(187112)
    change = [i*g.choice([-1, 1]) for i in range(1, n+1)]
    g.shuffle(change)
    g.shuffle(rows)
    return n, [tuple((1 if j > 0 else -1)*change[abs(j)-1] for j in r)
               for r in rows]


def signed_vectors(rows):
    return [total(label(j) for j in r) for r in rows]


def safe(n, incidence, g, width):
    """Initial labels independent. Change one name on each zero row."""
    q = 1 << width
    colors = [g.getrandbits(width) for _ in range(2*n)]
    before = [linear(colors, m) for m in incidence]
    changed = 0
    for m in incidence:
        if linear(colors, m):
            continue
        j = m & -m
        forb = {linear(colors, a) for a in incidence if a & j}
        colors[j.bit_length()-1] ^= next(x for x in range(1, q) if x not in forb)
        changed += 1
    rhs = [linear(colors, m) for m in incidence]
    assert all(rhs) and changed <= before.count(0)
    return changed, colors, rhs


def with_zeros(pivots, masks, rhs):
    """Return the common elimination across all r bits, None on conflict."""
    pivots = pivots.copy()
    for m, c in zip(masks, rhs, strict=True):
        while m:
            i = m.bit_length()-1
            if i not in pivots:
                pivots[i] = m, c
                break
            row, tag = pivots[i]
            m ^= row
            c ^= tag
        else:
            if c:
                return None
    return pivots


def trial(n, masks, rhs):
    """Keep only viable critical-row labels using affine extension tests."""
    if not all(rhs):
        return None
    pivots = with_zeros({}, masks, rhs)
    if pivots is None:
        return None
    opts = [{(j, c) for j in [2*i, 2*i+1] for m, c in zip(masks, rhs)
             if m >> j & 1} for i in range(n)]
    while True:
        old_count = len(pivots)
        for i, group in enumerate(opts):
            keep = set()
            for j, tag in group:
                if with_zeros(pivots, [1 << j, 1 << (j ^ 1)], [tag, 0]) is not None:
                    keep.add((j, tag))
            if not keep:
                return None
            opts[i] = keep
            for m in [1 << (2*i), 2 << (2*i), 3 << (2*i)]:
                answers = {tag if m >> j & 1 else 0 for j, tag in keep}
                if len(answers) == 1:
                    pivots = with_zeros(pivots, [m], list(answers))
                    if pivots is None:
                        return None
        if old_count == len(pivots):
            break
    return [sorted(group) for group in opts], len(pivots)


def read(n, rows, masks, rhs, cap):
    t = trial(n, masks, rhs)
    if t is None:
        return None
    opts, rank = t
    choices = [sorted({1-(j & 1) for j, _ in group}) for group in opts]
    count = sum(len(c) == 2 for c in choices)
    if count > cap:
        return None
    for w in product(*choices):
        x = sum(z << j for j, z in enumerate(w))
        if not holds(rows, x):
            continue
        dead = [1 << (2*i+w[i]) for i in range(n)]
        if with_zeros({}, masks+dead, rhs+[0]*n) is not None:
            return x, count, rank
    return None


def run(layers):
    n, rows = old(layers)
    masks = signed_vectors(rows)
    degree = max(Counter(a for row in rows for a in row).values())
    width = (2*degree-1).bit_length()
    g = Random(606)
    edits = 0
    for i in range(512):
        fixed, colors, rhs = safe(n, masks, g, width)
        edits += fixed
        result = read(n, rows, masks, rhs, 0)
        if result is None:
            continue
        x, free, rank = result
        k, sites, even = inspect(n, rows, x)
        assert k == 2 and free == 0 and rank == 2*n
        assert len(span(masks)) == n+2
        assert all(linear(colors, m) == c for m, c in zip(masks, rhs))
        print("names", n, "rows", len(rows), "D", degree, "width", width,
              "sites", sites, "even", even, "trial", i+1, "repairs", edits,
              "last", fixed, "word", x, flush=True)
        return n, rows, x, width, rhs
    raise AssertionError("trial cap")


def coefficient():
    n, rows, x, width, rhs = run(0)
    # Sum the products after expanding each local two-term factor. A
    # nonzero summand fixes all the retained colors by the selected signs.
    masks = signed_vectors(rows)
    all_x = []
    levels = Counter()
    for w in range(1 << n):
        if holds(rows, w):
            all_x.append(w)
        allow = sum(1 << (2*i+1-(w >> i & 1)) for i in range(n))
        pivots = {}
        failures = 0
        for mask, color in zip(masks, rhs):
            mask &= allow
            while mask:
                k = mask.bit_length()-1
                if k not in pivots:
                    pivots[k] = mask, color
                    break
                r, v = pivots[k]
                mask ^= r
                color ^= v
            else:
                failures |= color
        if len(pivots) != n:
            continue
        for k in range(width+1):
            if not failures & ((1 << k)-1):
                levels[k] += 1
        assert bool(failures) == (w != x)
    assert all_x == [x] and levels[width] == 1
    print("full column rank and common first targets", [levels[k] for k in range(width+1)])


def geometry():
    # For each r test every possible third point in the flat through
    # (a,0),(0,b) with a and b nonzero. Here axes include the origin.
    for r in range(2, 6):
        tags = range(1, 1 << r)
        axis = set(tags) | {i << r for i in tags} | {0}
        for a, b in product(tags, tags):
            x, y = a, b << r
            assert {z for z in axis if z ^ x ^ y in axis} == {x, y}
    print("axes through width 5")


def limited(masks, k, marked):
    """Erase entire oversized marked components. Then color nonzero pairs."""
    near = {}
    for m in masks:
        for j in support(m):
            near[j] = near.get(j, 0) | m
    marked &= sum(1 << i for i in near)
    keep = 0
    while marked:
        group = marked & -marked
        while True:
            bigger = group
            for i in support(group):
                for j in support(near[i]):
                    bigger |= marked & near[j]
            if bigger == group:
                break
            group = bigger
        if group.bit_count() <= 6*k and all(m & ~group for m in masks):
            keep |= group
        marked ^= group
    degree = max(Counter(j for m in masks for j in support(m)).values())
    out = {i: set() for i in near if not keep >> i & 1}
    for m in masks:
        pair = list(support(m & ~keep))
        assert pair
        if len(pair) == 2:
            i, j = pair
            out[i].add(j)
            out[j].add(i)
    order = []
    pending = set(out)
    while pending:
        a = min(pending, key=lambda j: (len(pending & out[j]), j))
        amount = len(pending & out[a])
        assert amount <= degree and amount*(amount+1) <= 12*k*degree
        order.append(a)
        pending.remove(a)
    colors = [0]*(max(near)+1)
    for a in reversed(order):
        forbidden = {colors[i] for i in out[a]}
        colors[a] = next(i for i in range(1, 2*degree+2, 2) if i not in forbidden)
    assert all(linear(colors, m) for m in masks)
    return keep, colors


def shadow():
    # Stress the pruning proof. The next list includes marks on every
    # actual residual site only for the independent check of the bound.
    n, rows = old(0)
    masks = signed_vectors(rows)
    x = next(w for w in range(1 << n) if holds(rows, w))
    off = sum(label((-1 if x >> i & 1 else 1)*(i+1)) for i in range(n))
    dead = [1 << j for j in support(off)]
    req = 0
    pivot = {}
    for m in masks:
        if (m & ~off).bit_count() == 1:
            pivot[m & ~off] = m
    for m in masks:
        req |= m ^ total(pivot[1 << j] for j in support(m & ~off))
    assert req.bit_count() == 8 and not req & ~off
    g = Random(1287)
    peak = count = 0
    # Include marks on missing signs, which the construction ignores.
    for mark in [req, *[g.getrandbits(2*n) for _ in range(1000)]]:
        keep, cols = limited(masks, 2, mark)
        peak = max(peak, max(cols))
        if not req & ~keep:
            rhs = [linear(cols, m) for m in masks]
            assert with_zeros({}, masks+dead, rhs+[0]*n) is not None
            count += 1
    assert count >= 1
    print("1001 markings, max odd label", peak, "full support retained", count)


def dense():
    # c guards with different negative pins, each used as a false literal.
    for p in [7, 15, 31, 63, 127]:
        for h in [1, 3, p]:
            guards = list(range(4, 4+h))
            names = list(range(4+h, 4+h+p))
            rows = force(1, 2, 3)
            rows += [(-j, 1, 2) for j in guards]
            rows += [(j, 1, 2) for j in names]
            rows += [(i, j, guards[a % h])
                     for a, (i, j) in enumerate(combinations(names, 2))]
            n = 3+p+h
            x = sum(1 << (j-1) for j in names)
            assert inspect(n, rows, x)[0] == h+1
            colors = [0]*(2*n)
            for j, c in zip([-1, -2, -3], [1, 2, 4]):
                colors[label(j).bit_length()-1] = c
            for j in guards:
                colors[label(-j).bit_length()-1] = 1
            for j in names:
                colors[label(j).bit_length()-1] = j-3-h
            assert all(linear(colors, m) for m in signed_vectors(rows))
    print("15 forced cliques through size 127, surplus h+1")


def signed(n, clauses, word, seed):
    rng = Random(seed)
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
    geometry()
    coefficient()
    shadow()
    dense()
    n, rows, word, _, _ = run(3)
    for seed in [4101, 4102]:
        signed(n, rows, word, seed)
