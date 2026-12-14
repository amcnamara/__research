"""Width-three feedback and the separate growing-width simultaneous test.

All old edge bits are free for the extension tests. The even graph, its
one-edge repair and all their literal vertex indicators come from the
signed ordinary-PC construction. These tests do not solve the growing PC.
"""
from collections import Counter
from itertools import product
from random import Random

from check_even_matching_equations_on_twin_hole_graphs import (
    doubled, graph, vertex_axiom)


def binary():
    # Three old coordinates and two simultaneous outputs. The strongest
    # width-two definition of a graph permits exactly its pair projections.
    valid = []
    pairs = [(i, j) for i in range(5) for j in range(i)]

    def proj(word, i, j):
        return 1 << ((word >> i & 1) + 2*(word >> j & 1))

    views = [tuple(proj(w, i, j) for i, j in pairs) for w in range(32)]
    for out in product(range(4), repeat=8):
        image = [x + 8*y for x, y in enumerate(out)]
        masks = [0]*len(pairs)
        for w in image:
            for j, t in enumerate(views[w]):
                masks[j] |= t
        if any(w not in image and all(t & m for t, m in zip(views[w], masks))
               for w in range(32)):
            continue
        for bit in range(2):
            assert any(all(((out[x] ^ out[0]) >> bit & 1) == (x >> i & 1)
                           for x in range(8)) for i in range(4))
        valid.append(out)
    assert len(valid) == 64
    print('binary', 4**8, len(valid))


def bad_square():
    # Displacements into the transverse plane need not coincide.
    f = lambda x: (x & 1) * (((x >> 1) ^ (x >> 2)) & 1)
    plane = {0, 1, 6, 7}  # last coordinate equals second
    assert {x & 3 for x in plane} == set(range(4))
    assert all(f(x) == 0 for x in plane)
    assert sum(map(f, range(4))) == 1
    assert not any(all((a ^ z) in plane for a in range(4)) for z in range(8))
    assert {f(1) ^ f(5), f(0) ^ f(4)} == {0, 1}


def prefix(b):
    # Cyclic sum of three consecutive hidden names, invertible for 3 ∤ b.
    mask = (1 << b) - 1

    def linear(z):
        return z ^ (z >> 1 | (z & 1) << (b-1)) ^ (z >> 2 | (z & 3) << (b-2))

    inv = {linear(z): z for z in range(mask+1)}
    assert len(inv) == mask+1
    cells = {}
    outputs = {}
    for x in range(1 << (b*b)):
        prior = emitted = cuts = 0
        for j in range(b):
            row = (x >> (j*b)) & mask
            if not prior:
                # Pin all bits on a complete row or any missing bit.
                choose = mask if row == mask else ((mask ^ row) & -(mask ^ row))
                cuts |= choose << (j*b)
            prior |= (row == mask)
            emitted |= prior << j
        z = inv[emitted]
        # Directly test the simultaneous equations from the raw argument.
        for j in range(b):
            i = (linear(z) >> j) & 1
            prev = int(j > 0 and linear(z) >> (j-1) & 1)
            assert i == (prev | int((x >> (j*b)) & mask == mask))
        assert cells.setdefault((cuts, x & cuts), z) == z
        outputs[x] = z

    hit = Counter()
    for (s, t), z in cells.items():
        free = ((1 << (b*b))-1) ^ s
        w = free
        while True:
            assert outputs[w | t] == z
            hit[w | t] += 1
            if not w:
                break
            w = (w-1) & free
    assert len(hit) == len(outputs) and max(hit.values()) > 1
    corners = (0, 1, mask ^ 1, mask)
    defect = 0
    queries = 0
    for x in corners:
        defect ^= outputs[x]
        queries |= next(s for s, t in cells if x & s == t)
    assert defect and all(s & queries for s, t in cells)
    count = sum(linear(y) >> (b-1) for y in outputs.values())
    assert count % 2 and max(s.bit_count() for s, t in cells) == 2*b-1
    print('prefix', b, len(outputs), len(cells), queries.bit_count(), count)


def build(n, b, copies, twisted):
    """Old names 0..n-1. All named definitions have exactly three slots."""
    top = n
    names = []
    rules = []

    def new():
        nonlocal top
        name = top
        top += 1
        return name

    def gate(a, c, op='xor', z=None):
        if z is None:
            z = new()
        assert len({z, a, c}) == 3
        rules.append((z, op, a, c))
        return z

    for bank in range(copies):
        y = [(new(), new()) for _ in range(2*b+1)]
        names.append(y[0])
        for j in range(2*b+1):
            p, q = y[(j+1) % len(y)]
            s = gate(p, q)
            if j == 2*b:
                a, d = (q, s) if twisted else (p, q)
            else:
                flag = j if j < b else 2*b-1-j
                u, v = (s, p) if j < b else (q, s)
                a = gate(p, gate(flag, u, 'and'))
                d = gate(q, gate(flag, v, 'and'))
            base = b + 2*(bank*len(y)+j)
            assert base + 1 < n
            gate(base, a, z=y[j][0])
            gate(base+1, d, z=y[j][1])
    assert len(rules) == top-n == (14*b + 3)*copies
    assert {z for z, _, _, _ in rules} == set(range(n, top))
    return names, rules


def eliminate(n, b, rules, control):
    # A pivot map on hidden columns with symbolic linear old right sides.
    pivots = {}
    old = []
    for z, op, a, c in rules:
        if op == 'and':
            assert a < b
            args = (z, c) if control >> a & 1 else (z,)
        else:
            args = (z, a, c)
        row = sum(1 << i for i in args)
        while row and (key := row.bit_length()-1) in pivots:
            row ^= pivots[key]
        if row.bit_length() <= n:
            old.append(row)
        else:
            pivots[row.bit_length()-1] = row
    rank = len(pivots)
    forms = [1 << i for i in range(n)]
    if old:
        return rank, old
    for i in range(n, n+rank):
        p = pivots[i] ^ (1 << i)
        f = 0
        while p:
            f ^= forms[(p & -p).bit_length()-1]
            p &= p-1
        forms.append(f)
    for z, op, a, c in rules:
        rhs = forms[a] ^ forms[c] if op == 'xor' else (control >> a & 1)*forms[c]
        assert forms[z] == rhs
    return rank, forms


def score(n, edges, x):
    losses = 0
    for v in range(n):
        ids = [i for i, edge in enumerate(edges) if v in edge]
        fail = vertex_axiom([{(i,)} for i in ids])
        raw = sum(all(x >> i & 1 for i in term) for term in fail) % 2
        assert raw == (sum(x >> i & 1 for i in ids) != 1)
        losses += raw
    return losses


def cyclic(h, seed, b, copies):
    n, edges, _ = doubled(h, graph(h, seed))
    pi = Random(seed).sample(range(h), h)
    hole = pi.index(h-1)
    shift = n//2
    extra = (hole, hole+shift)
    wanted = {(a+i, a+h+j) for a in (0, shift)
              for i, j in enumerate(pi) if j < h-1}
    word = sum(1 << edges.index(e) for e in wanted)
    assert score(n, edges, word) == 2
    assert extra not in edges
    assert score(n, edges+[extra], word | 1 << len(edges)) == 0
    for old in (len(edges), len(edges)+1):
        roots, rules = build(old, b, copies, True)
        broken = build(old, b, copies, False)[1]
        highest = [0]*(2*copies)
        for control in range(1 << b):
            rank, forms = eliminate(old, b, rules, control)
            assert rank == len(rules)
            # Coefficient of the product of every selector, for each old data column.
            for bank, pair in enumerate(roots):
                for i, name in enumerate(pair):
                    highest[2*bank+i] ^= forms[name]
            missing_rank, residual = eliminate(old, b, broken, control)
            assert missing_rank == len(rules)-2*copies
            assert len(residual) == 2*copies
            # The residual checks on the independent old data have full row rank.
            pivots = {}
            for row in residual:
                assert row >> b << b == row
                while row.bit_length() in pivots:
                    row ^= pivots[row.bit_length()]
                assert row
                pivots[row.bit_length()] = row
        assert all(highest)
        print('cyclic', n, old, b, copies, len(rules), rank, missing_rank,
              [r.bit_count() for r in highest[:2]])


if __name__ == '__main__':
    binary()
    bad_square()
    for b in (2, 4):
        prefix(b)
    cyclic(20, 4, 4, 4)
    cyclic(64, 38, 6, 6)
