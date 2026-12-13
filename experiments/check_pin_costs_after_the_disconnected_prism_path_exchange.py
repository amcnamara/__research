"""Check disconnected path orders and true pin weights on the 11,753,392-site active sign."""
from collections import defaultdict, deque
from itertools import chain, permutations, product

import numpy as np

from check_disconnected_transitivity_on_the_permuted_regular_bit import bridge
from putting_the_marked_tensor_cell_between_two_isolated_checks import model
from orienting_disconnected_cubic_checks_by_transitive_comparison import propagate, Refusal


def direct(paths, n):
    """Filter orders by raw ranks along every path, allowing either direction."""
    def possible(seq, p):
        groups = {x: i for i, part in enumerate(p) for x in part}
        ranks = [groups[x] for x in seq if x in groups]
        return ranks == sorted(ranks) or ranks[::-1] == sorted(ranks)
    # The first path fixes both endpoints up to swaps and reversal. The other
    # core path has the same first and last pairs and compares all missing
    # labels except 5 to both these pairs. The last path sandwiches 5.
    out = set()
    for inner in permutations(range(2, n - 2)):
        t = (0, 1) + inner + (n - 2, n - 1)
        if all(possible(t, p) for p in paths):
            for a, b in product(permutations(t[:2]), permutations(t[-2:])):
                q = a + inner + b
                out.update((q, q[::-1]))
    return out


def small():
    for bridge in (True, False):
        paths = (((0, 1), (2,), (3,), (4,), (8, 9)), ((0, 1),) +
                 (((3,),) if bridge else ()) +
                 ((6,), (7,), (8, 9)), ((2, 4), (5,), (6, 7)))
        expected = direct(paths, 10)
        assert expected == set(ordered(paths, 10))
        print(bridge, len(expected), sorted(
            t for t in expected if t[:2] == (0, 1) and t[-2:] == (8, 9)))
        assert len(expected) == (8 if bridge else 16)
        for flips in product((1, -1), repeat=3):
            options = [tuple(tuple(reversed(group)) for group in p[::d])
                       for p, d in zip(paths, flips)]
            for pp in permutations(options):
                try:
                    got = propagate(pp, set(range(10)))
                except Refusal:
                    assert not bridge
                else:
                    assert bridge and set(got) == expected


def ordered(paths, n):
    """Enumerate orientations, then build each order from its possible next elements."""
    def extend(prefix, remaining, arcs):
        if not remaining:
            yield prefix
        else:
            for x in remaining:
                if not (arcs[x] & remaining):
                    yield from extend(prefix + (x,), remaining - {x}, arcs)
    for signs in product((1, -1), repeat=len(paths)):
        arcs = [set() for _ in range(n)]
        for path, d in zip(paths, signs):
            # Adjacent group constraints only. No closure, no order recovery shortcut.
            p = path[::d]
            for lhs, rhs in zip(p, p[1:]):
                for x in rhs:
                    arcs[x].update(lhs)
        yield from extend((), set(range(n)), arcs)


def full_support():
    from putting_the_marked_tensor_cell_between_two_isolated_checks import paths
    data = [(tuple(r[:2]),) + tuple((x,) for x in r[2:-2]) + (tuple(r[-2:]),) for r in paths()]
    assert sum(22 in p for p in paths()) == 2
    choices = list(ordered(data, 64))
    assert len(choices) == len(set(choices)) == 8 and tuple(range(64)) in choices
    for mult in (1, 2):
        for mask in range(64):
            pp = [p[::-1] if mask >> i & 1 else p for i, p in enumerate(data)]
            if mult == 2:
                pp.extend(p[::-1] for p in data)
            assert set(propagate(pp, set(range(64)))) == set(choices)


def cycle_solutions(n, broken):
    """All cyclic words. For the broken version the new taps impose x0=x1 and x2=0."""
    costs = []
    for x, y in product((0, 1), repeat=2):
        triple = (x, y, x ^ y)
        if broken and x != y:
            continue
        if all(triple[(n + i) % 3] == triple[i] for i in range(2)):
            costs.append((n // 3) * sum(triple) + sum(triple[:n % 3]))
    return sorted(costs)


def solve(m, core):
    """Start with 64 independent symbols at only one end of each visible data chain."""
    n = m.c.unpadded * 2
    b = m.finish
    R = m.k
    a = m.fixed

    def label(i):
        if i < n:
            return i
        if i < a or i >= b:
            assert i == b or (i - n) % 5 < 3
            return None
        j, r = divmod(i - a, 3 * R)
        return n + 3 * j + r % 3
    eq = []
    for row in core:
        ids = [p for i in row if (p := label(int(i))) is not None]
        assert len(set(ids)) == len(ids)
        eq.append(set(ids))
    eq.extend(set(range(n + i, n + i + 3)) for i in range(0, 48, 3))
    costs = [0] * len(eq)
    incident = defaultdict(set)
    for i, e in enumerate(eq):
        for v in e:
            incident[v].add(i)
    assigned = {}
    actions = deque((i * m.c.rep, 1 << i) for i in range(64))
    while actions:
        v, a = actions.popleft()
        if v in assigned:
            continue
        assigned[v] = a
        for i in incident[v]:
            eq[i].remove(v)
            costs[i] ^= a
            if len(eq[i]) == 1:
                w, = eq[i]
                actions.append((w, costs[i]))
    print("symbols", len(assigned), n + 48, "mark", assigned[m.marker])
    assert len(assigned) == n + 48 and not any(eq)
    span = {}
    for row in costs:
        while row:
            v = row & -row
            if v not in span:
                span[v] = row
                break
            row ^= span[v]
    assert len(span) == 63
    missing, = set(1 << i for i in range(64)) - set(span)
    values = missing
    for v in sorted(span, reverse=True):
        if (span[v] & values).bit_count() & 1:
            values ^= v
    out = np.zeros(m.size, dtype=np.uint8)
    for i, a in assigned.items():
        bit = (a & values).bit_count() & 1
        if i < n:
            out[i] = bit
        else:
            j, r = divmod(i - n, 3)
            out[m.fixed + 3 * j * R + r:m.fixed + 3 * (j + 1) * R:3] = bit
    assert out[m.marker]
    print("kernel", values, int(out.sum()))
    return out


def generated(m):
    rows = np.fromiter(chain.from_iterable(m.rows()), dtype=np.int32, count=-1).reshape(-1, 3)
    assert rows.shape == (m.size, 3)
    return rows


def scan(m, rows):
    """Certify every compressed repetition equality and all exposed zero taps."""
    b = m.finish
    old = 2 * m.c.unpadded
    k = m.k
    start = b - 16 * (3 * k - 2)
    stop = start - 4 * m.groups
    T = rows[stop:start].reshape(-1, 4, 3)
    taps = np.arange(old, m.fixed, 5, dtype=np.int32)
    assert np.all(T - taps[:, None, None] == np.array([[0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 2]]))
    for j, x in enumerate(rows[start:b].reshape(16, 3 * k - 2, 3)):
        z = x[::3]
        assert np.all(z.ravel() == np.arange(m.fixed + j * 3 * k, m.fixed + (j + 1) * 3 * k))
        assert np.all(x[1::3] - z[:-1] == [3, 0, 0])
        assert np.all(x[2::3] - z[:-1] == [0, 3, 0])
    for i in range(b, m.size, 100000):
        T = rows[i:i + 100000]
        assert np.all(T == b + (np.arange(i - b, i - b + len(T))
                      [:, None] + np.arange(3)) % (m.size - b))
    assert np.all(np.bincount(rows.ravel(), minlength=m.size) == 3)
    assert rows[0, 1] == old
    before = rows[:b].copy()
    bridge(m, rows)
    first = b + 5
    assert rows[0, 1] == b
    before[0, 1] = b
    assert np.array_equal(rows[:b], before)
    assert np.array_equal(rows[b:b + 4] - b, [[0, 3, 4], [1, 3, 4], [2, 3, 4], [0, 1, 2]])
    assert tuple(rows[b + 4]) == (old, first, first + 1)
    assert tuple(rows[first]) == (b + 1, b + 2, first + 2)
    d = m.size - first
    for i in range(first + 1, m.size, 100000):
        T = rows[i:i + 100000]
        assert np.all(T == first +
                      (np.arange(i -
                                 first, i -
                                 first +
                                 len(T))[:, None] +
                          np.arange(3)) %
                      d)
    return solve(m, before[:stop])


def check(r, w):
    h = np.empty(len(r), dtype=np.uint8)
    for i in range(0, len(r), 100000):
        a, b, c = r[i:i + 100000].T
        h[i:i + len(a)] = w[a] ^ w[b] ^ w[c]
    return h


def active(blind):
    from orienting_disconnected_cubic_checks_by_transitive_comparison import read
    m, reference = model()
    rows = generated(m)
    print("N t k groups excess", m.size, m.t, m.k, m.groups, m.size - m.finish)
    assert m.size == 8 * m.t == 11753392
    words = []
    for flip in (0, 1):
        source = sum(1 << (16 * i + 4 * j + l) for i, j, l in product((1, 2), repeat=3))
        w = np.frombuffer(m.lift(source), dtype=np.uint8)
        w[m.marker] ^= flip
        if flip:
            w[m.fixed:m.finish].reshape(16, m.k, 3)[:, 2:2 + m.k // 512, :] ^= 1
        words.append((w, check(rows, w)))
    delta = scan(m, rows)
    assert not check(rows, delta).any()
    assert bytes(delta) == m.lift(reference)
    b = m.finish
    assert m.groups == 12334
    d = m.size - b
    assert cycle_solutions(d, False) == [0] + [2246972] * 3
    assert cycle_solutions(d - 5, True) == [0]
    assert 2246972 > m.t
    assert not delta[2 * m.c.unpadded:m.fixed].any() and not delta[b:].any()
    assert int(delta.sum()) == 3118144
    for w, rhs in words:
        assert np.array_equal(check(rows, w), rhs)
        assert not w[2 * m.c.unpadded:m.fixed].any() and not w[b:].any()
        print("pin and exact costs", w[m.marker], int(w.sum()), int((w ^ delta).sum()))
        assert int(w.sum()) + 2 * (m.groups + 1) <= m.t < int((w ^ delta).sum())
    if not blind:
        return
    # Reverse the named columns and move each row, with no address supplied to read.
    new_mark = m.size - 1 - m.marker
    rows = m.size - 1 - rows
    rows.sort(axis=1)
    rows = rows[::-1].copy()
    for w, rhs in words:
        info = {}
        got = read(rows, bytearray(rhs[::-1]), new_mark, info)
        print("read", got, new_mark, info)
        assert got == w[m.marker] and info["orders"] == 8 and info["valid"] == 2


if __name__ == "__main__":
    import sys
    small()
    full_support()
    active("--blind" in sys.argv)
