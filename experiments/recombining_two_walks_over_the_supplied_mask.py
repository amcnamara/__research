"""Two fixed permutations selecting actual unary modes, with a mask clock.

Requires Python 3 and NumPy plus the switch parser's dependencies. Small
instances keep the data coordinate throughout the continuous route.
Large checks work in the invariant subspace identified by each clock
value. No time-dependent solver, output postselection or supplied chart.
"""
from math import ceil, cos, log2, sin
from random import Random

import numpy as np

from correcting_unknown_triples_before_the_forced_sign import canon
from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, Lift, graph, parity, solve, tables, unpack)


def cycle(k, b):
    """2k blocks of b coordinates. Two adjacent blocks meet at a pair."""
    out = [0]
    m = 1 << b
    for block in range(2*k):
        move = block*b
        out.extend((j ^ (j >> 1)) << move for j in range(1, m))
        if block < 2*k-1:
            out.append(out[-1] ^ (1 << (move+b)))
    assert len(out) == 2*k*m and len(set(out)) == len(out)
    assert all((x ^ out[j-1]).bit_count() == 1 for j, x in enumerate(out))
    return out


def routes(k, b, target):
    # Each endpoint is moved to the same label before mixing a clock edge.
    # Controller bits can skip a request with zero target in that block.
    labels = cycle(k, b)
    m = 1 << b
    at = {v: j for j, v in enumerate(labels)}
    moves = []
    for arm in range(2):
        path = []
        for j in range(k):
            block = j if not arm else 2*k-1-j
            x = target & ((m-1) << (block*b))
            start = j*m*(-1 if arm else 1)
            goal = start
            if x:
                goal = at[x]-arm*len(labels)
            stop = (j+1)*m*(-1 if arm else 1)
            assert abs(goal-start) + abs(stop-goal) == m
            path.append((start, goal, stop, bool(x)))
        moves.append(path)
    return labels, moves


def walk(pos, start, end, n):
    """Product of the two fixed involutions on the cycle."""
    step = 1 if start <= end else -1
    for i in range(start, end, step):
        edge = min(i, i+step)
        pos = (pos+(1 if (pos-edge) % 2 == 0 else -1)) % n
    return pos


def full_turns(k, b, target, s):
    labels, paths = routes(k, b, target)
    n = len(labels)
    phases = []
    for path in paths:
        p, sign = 0, 1
        for start, goal, stop, on in path:
            p = walk(p, start, goal, n)
            if on:
                sign *= (-1)**parity(s & labels[p])
            p = walk(p, goal, stop, n)
        assert p == n//2
        phases.append(sign)
    return phases[0]*phases[1]


def clock(k, w):
    # j in [-2w-4,k+2w+4]; the central k directed edges start at 0..k-1.
    j = np.arange(-2*w-4, k+2*w+5)
    def packet(center):
        v = np.maximum(0, 1-((j-center)/w)**2)**3
        return v/np.linalg.norm(v)
    t = k+2*w+4
    return j, packet(-w-2), packet(k+w+2), t


def rates(k, b, paths, labels, s, j):
    # Unitary rotations below are expressed in the frame (-i)^j.
    out = np.ones((2, len(j)-1))
    for a, path in enumerate(paths):
        for i, (_, goal, _, on) in enumerate(path):
            if on:
                out[a, i-j[0]] = (-1)**parity(labels[goal] & s)
    return out


def step_list(t, scale):
    return [0, 1]*(scale*t)


def rotate(v, l, r, signs, h):
    co, si = cos(h/2), sin(h/2)
    first, second = v[:, l], v[:, r]
    v[:, l], v[:, r] = (co*first-si*signs*second, co*second+si*signs*first)


def compact(k, b, target, s, w, scale):
    labels, paths = routes(k, b, target)
    j, f, g, t = clock(k, w)
    sig = rates(k, b, paths, labels, s, j)
    v = np.array([f, f])
    for bit in step_list(t, scale):
        left = slice(bit, -1, 2)
        right = slice(bit+1, None, 2)
        rotate(v, left, right, sig[:, bit::2], 1/scale)
    err = np.linalg.norm(v-sig.prod(axis=1)[:, None]*g, axis=1)
    xx = v[0] @ v[1]
    return v, xx, max(err)


def literal(k, b, target, s, w, scale):
    labels, paths = routes(k, b, target)
    n = len(labels)
    j, f, _, t = clock(k, w)
    state = np.zeros((2, len(j), n))
    state[:, :, 0] = f
    # Even and odd fixed matchings. For a chosen edge, gather either
    # position at the indexed request, apply the signed rotation, undo.
    def perm(x, y):
        return np.array([walk(i, x, y, n) for i in range(n)])
    def cursor(a, z):
        return max(0, min(k, z))*(1 << b)*(1 if not a else -1)
    def encode(direction):
        for a in range(2):
            for loc, z in enumerate(j):
                path = (0, cursor(a, z))
                state[a, loc, perm(*path[::direction])] = state[a, loc].copy()
    signs = np.array([(-1)**parity(x & s) for x in labels])
    gather, mark = [], []
    for parity_bit in range(2):
        rot = np.ones((2, len(j)//2, n))
        send = np.empty((2, len(j), n), dtype=int)
        send[:] = np.arange(n)
        for a in range(2):
            for i, z in enumerate(j[:-1]):
                if i % 2 == parity_bit and 0 <= z < k:
                    start, goal, stop, on = paths[a][z]
                    send[a, i] = perm(start, goal)
                    send[a, i+1] = perm(stop, goal)
                    if on:
                        rot[a, i//2] = signs
        gather.append(send)
        mark.append(rot)
    def run(direction):
        for bit in step_list(t, scale)[::direction]:
            indices = gather[bit]
            temp = np.empty_like(state)
            np.put_along_axis(temp, indices, state, axis=2)
            rotate(temp, slice(bit, -1, 2), slice(bit+1, None, 2),
                   mark[bit], direction/scale)
            state[:] = np.take_along_axis(temp, indices, axis=2)
    original = state.copy()
    encode(1)
    run(1)
    encode(-1)
    assert np.count_nonzero(state[:, :, 1:]) == 0
    v, xx, err = compact(k, b, target, s, w, scale)
    assert np.max(abs(state[:, :, 0]-v)) < 1.e-12
    encode(1)
    run(-1)
    encode(-1)
    return xx, err, np.max(abs(state-original))


def old_print(n, true):
    source = [(1, 2, sign*(i+3)) for i in range(n) for sign in (-1, 1)]
    t = tables(n+2, source, [3, 5]+[(1 << (i+3)) ^ ((true >> i) & 1)
                                  for i in range(n)])
    return graph(t)


def physical(n, b, true, seed, fixed=False):
    k = n//(2*b)
    assert n == k*b*2
    rec, edges = old_print(n, true)
    lift = Lift(len(rec), edges)
    # These checks use original names ordered by the unary table list.
    count = lift.n
    if fixed:
        # Put the first pair of EVERY ring into a prefix of fixed addresses.
        # Do not transmit the old positions alongside the packed shift.
        pairs = [p[0]+i for p in lift.ports for i in (0, 1)]
        avoid = set(pairs)
        order = pairs+[j for j in range(1, count+1) if j not in avoid]
        new = {x: i+1 for i, x in enumerate(order)}
        rows = {canon(new[abs(t)]*(1 if t > 0 else -1) for t in c) for c in lift.rows}
        del pairs, avoid, order, new
    else:
        rows = lift.rows
    del lift
    graph_out, chart, _ = unpack(rows)
    r = Reader(graph_out)
    word = solve(r.n, r.equations)
    assert r.accepts(word)
    on = r.read(word)
    modes = [2*i+5 for i in range(n)]
    start, first = 1, []
    for v in range(len(graph_out)):
        first.append(start)
        start += 3*(3*len(graph_out)+graph_out.degree(v))
    if fixed:
        first = [2*i+1 for i in range(len(graph_out))]
    active = [first[i] for i in modes]
    recovered = sum(1 << i for i, v in enumerate(modes) if v in on)
    assert recovered == true
    def lift_word(chosen):
        dec = chart(chosen)
        # Set the free roots to 0. Coordinate 0 holds the tag constant.
        v = [True]+[bool(dec[u][1]) for u in range(1, count+1)]
        assert all(any(v[abs(z)] == (z > 0) for z in row) for row in rows)
        return int(''.join('1' if z else '0' for z in v[::-1]), 2)
    shifts = [3 << i for i in active]
    x = lift_word(on)
    for pattern in cycle(k, b):
        y = lift_word({v for i, v in enumerate(modes) if pattern >> i & 1})
        assert sum(parity(y & h) << i for i, h in enumerate(shifts)) == pattern
    # Selected legal rows. First require odd parity on each recovered
    # table, forcing the entire transversal by the within-table edges.
    # Pin all free roots of its chart to zero. Add a constant to test
    # both acceptance and a dead branch. Unused rows and the mask beyond
    # the first power are set to zero.
    roots = set(a for a, _ in chart(on).values())
    table_rows = [1 ^ sum(3 << first[v] for v in tab) for tab in r.tables]
    width = len(roots)+len(table_rows)+1
    assert width <= count
    assert x >> (count+1) == 0 and x & 1
    pins = int(''.join('1' if z in roots else '0' for z in range(count, -1, -1)), 2)
    def passes(y, dead=False):
        return (not parity(y & int(dead)) and
                all(not parity(y & v) for v in table_rows) and
                not (pins & y))
    assert passes(x) and not passes(x, True) and not passes(1)
    assert not passes(x ^ (1 << min(roots)))
    assert sum(parity(x & h) << i for i, h in enumerate(shifts)) == recovered
    baseline = Random(seed).getrandbits(count+1)
    for i in active:
        baseline &= ~(1 << i)
    trials = 0
    for s in range(1 << n):
        h = baseline ^ sum(a for i, a in enumerate(shifts) if s >> i & 1)
        for z in (0, 1):
            observed = (-1)**(parity(x & baseline) ^ z)*full_turns(k, b, recovered, s)
            assert observed == (-1)**(parity(x & h) ^ z)
            trials += 1
    print("sites, clauses, width, path, polarities", count, len(rows), width, 2*k*(1 << b), trials)
    if fixed:
        # A second test uses the same entire bank for all pin strings:
        # first pairs on consecutive table records, dormant rows zero.
        common = []
        lower = 0
        for tab_size in [2]*(n+2)+[7]*(2*n)+[1]*(n+2):
            common.append(1 ^ sum(3 << first[i] for i in range(lower, lower+tab_size)))
            lower += tab_size
        assert lower == len(graph_out)
        # Every active row must be identically zero on the product.
        mode = chart(on)
        def constant(z):
            free = set()
            for i in range(1, len(first)*2+1):
                if z >> i & 1:
                    free.symmetric_difference_update({mode[i][0]})
            return not free
        assert all(constant(row) and not parity(x & row) for row in common)
        mask0 = common[-1] ^ 1
        for s in range(1 << n):
            h = mask0 ^ sum(z for i, z in enumerate(shifts) if s >> i & 1)
            assert constant(h)
            assert (-1)**parity(x & h) == -full_turns(k, b, recovered, s)
            assert not constant(h ^ (1 << active[0]))
        return (count, width, (baseline, mask0, *common), *active)


def check_addresses():
    # In the original consecutive indexing the shifted pair numbers alone
    # encode each pinned bit. Check this over every six-bit pin pattern.
    n = 6
    positions = {}
    counts = set()
    for true in range(1 << n):
        v, e = old_print(n, true)
        counts.add((len(v), len(e)))
        deg = [0]*len(v)
        for i, j in e:
            deg[i] += 1
            deg[j] += 1
        positions[true] = [1+3*sum(3*len(v)+d for d in deg[:2*i+5]) for i in range(n)]
        assert positions[true] == [base+3*((true >> i) & 1)
                                   for i, base in enumerate(positions[0])]
    assert len(counts) == 1
    print("leaking address tuples", len({tuple(p) for p in positions.values()}))
    # Same random mask residue, widths and shifted positions after relabeling.
    records = {physical(2, 1, t, 2451, fixed=True) for t in range(4)}
    assert len(records) == 1
    z = records.pop()
    print("packed sites, width, marked offsets", *z[:2], *z[3:])


def run():
    for k, b in ((1, 1), (2, 1), (2, 2)):
        n = 2*k*b
        for x in range(1 << n):
            for s in range(1 << n):
                assert full_turns(k, b, x, s) == (-1)**parity(x & s)
        print("blocks, width, all phase tests", 2*k, b, 4**n)
    for k, b, x in ((2, 1, 9), (2, 2, 155)):
        n = 2*k*b
        observed = [(literal(k, b, x, s, 4, 6), (-1)**parity(x & s))
                    for s in range(1 << n)]
        score = min(v[0]*y for v, y in observed)
        reverse = max(v[2] for v, _ in observed)
        assert score > .8 and reverse < 1.e-11
        print("raw arms, queries, worst signed and inverse error", 2, 1 << n,
              round(score, 9), f"{reverse:.3g}")
    for k in (8, 32, 128, 512, 2048):
        b = 2
        x = (1 << (2*b*k))-1
        s = Random(k).getrandbits(2*b*k)
        w, scale = ceil(k/log2(k)), ceil(log2(k)**2)
        v, xx, err = compact(k, b, x, s, w, scale)
        assert abs(np.linalg.norm(v[0])-1) < 1.e-9
        print("steps, exposure, norm error, signed bias", k, k+2*w+4,
              round(err, 8), round(xx*(-1)**parity(s), 9))


if __name__ == '__main__':
    import sys
    run()
    if '--packed' in sys.argv:
        check_addresses()
    if '--print' in sys.argv:
        physical(4, 1, 9, 72)
    if '--large' in sys.argv:
        physical(8, 2, 155, 81)
