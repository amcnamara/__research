"""Repeated mask phases and individual address costs on the recovered print.

The basis and address check uses no transcription of the old equations.
The graph-level sweep has a separate, known copy of the input for comparison.
"""
from collections import Counter, deque
from itertools import product
from math import comb
from random import Random

import numpy as np

from recovering_the_public_checks_inside_a_scrambled_switch_graph import (
    Reader, parity, public_graph, solve, tables,
)


def bits(x):
    while x:
        yield x & -x
        x &= x-1


def handles(reader, large):
    """Read projected characters of all gate, pin and clause predicates.

    Number the projected input variables by their inferred chain order.
    The first two primary coordinates common to every clause are omitted.
    """
    shared = (1 << reader.n)-1
    for m, _ in reader.clauses:
        shared &= m
    assert shared.bit_count() == 2
    data = shared ^ ((1 << reader.n)-1)
    G = {0, *bits(data)}
    prev = {b: 0 for b in bits(data)}
    for tab in reader.tables:
        forms = {m for tests in tab.values() for m, a in tests}
        # A table's projected observation has rank at most two.
        span = {0}
        for m in forms:
            span |= {x ^ (m & data) for x in span}
        assert len(span) <= 4
        G.update(span)
        if len(tab) == 4:
            # A middle gate carries a prefix followed by one new primary.
            first, second = next(iter(tab.values()))
            p = first[0]
            b = second[0]
            if p.bit_count() >= 2 and b & data:
                prev[b] |= p & data
    order = []
    assigned = 0
    while assigned != data:
        possible = [b for b in prev if not assigned & b and not prev[b] & ~assigned]
        if large:
            assert len(possible) == 1
        v = min(possible)
        assigned |= v
        order.append(v)

    def pack(x):
        return sum(1 << i for i, b in enumerate(order) if b & x)

    return {pack(m) for m in G}, pack


def canonical(n):
    return {0, *(1 << i for i in range(n))} | {
        ((1 << j)-1) ^ e for j in range(1, n+1) for e in [0, *(1 << i for i in range(j))]}


def price(n, target):
    # Right-to-left. A paid prefix may absorb one single bit no farther
    # right. State = last stripe value, unspent holes of longer prefixes.
    dp = {(0, 0): (0, 0)}
    for j in reversed(range(n)):
        new = {}
        for (last, free), (dist, y) in dp.items():
            for flag in (0, 1):
                b = free + (flag ^ last)
                mis = int(((target >> j) & 1) != flag)
                key = (flag, max(0, b-mis))
                val = dist + (flag ^ last) + int(b < mis), y | (flag << j)
                if key not in new or val < new[key]:
                    new[key] = val
        dp = new
    cost, y = min(dp.values())
    slots = []
    out = []
    for j in reversed(range(n)):
        if (y ^ (y >> 1)) >> j & 1:
            slots.append(len(out))
            out.append((2 << j)-1)
        if (y ^ target) >> j & 1:
            if slots:
                out[slots.pop()] ^= 1 << j
            else:
                out.append(1 << j)
    assert len(out) == cost
    assert total(out) == target
    return out


def total(arr):
    y = 0
    for x in arr:
        y ^= x
    return y


def distance(n):
    G = sorted(canonical(n)-{0})
    d = {0: 0}
    q = deque(d)
    while q:
        v = q.popleft()
        for g in G:
            tgt = v ^ g
            if tgt not in d:
                d[tgt] = d[v]+1
                q.append(tgt)
    return d


def positive_walks(n, r):
    # r one-hole prefixes and r mismatches, all paid with no unmatched bits.
    return comb(n-2*r, 2*r)*comb(2*r, r)//(r+1)


def metric():
    checks = 0
    for n in range(1, 15):
        d = distance(n)
        g = canonical(n)
        counts = Counter(d.values())
        for x, c in d.items():
            result = price(n, x)
            assert set(result) <= g and len(result) == c
        checks += len(d)
        for j in range(n//4+1):
            assert sum(counts[k] for k in range(j+1)) >= positive_walks(n, j)
        if n in (4, 8, 12, 14):
            print("distances", n, [counts[k] for k in range(max(counts)+1)])
    print("all shortest paths", checks)


def old(n, rng):
    assert n % 2 == 0
    k = n+2
    secret = rng.randrange(1 << k) | 1
    m = (1 << k)-1
    rows = [((m ^ (1 << i)) << 1) | parity(secret & (m ^ (1 << i)))
            for i in range(k)]
    rng.shuffle(rows)
    return tables(k, [(1, 2, 3+i) for i in range(n)], rows)


def recover(n, rng):
    t = old(n, rng)
    g, _ = public_graph(t, rng)
    reader = Reader(g)
    forms, pack = handles(reader, True)
    assert forms == canonical(n)
    x = solve(reader.n, reader.equations)
    assert reader.accepts(x)
    full = reader.read(x)
    assert len(full) == len(t) and not g.subgraph(full).number_of_edges()
    return forms, pack(x)


def interference():
    # With two bit slots per symbol, write s_0 = r, s_1 = r xor d.
    # A joint oracle returns their parity at the coherent input Y.
    n = 6
    N = 1 << n
    forms, secret = recover(n, Random(24))
    # Signed transform, unnormalized. Query value = r.1 xor d.Y.
    labels = np.arange(N)
    H = np.array([[1-2*parity(i & j) for j in range(N)] for i in range(N)])
    assert np.array_equal(H @ H.T, N*np.eye(N))
    responses = 0
    for d in range(N):
        ops = price(n, d)
        assert set(ops) <= forms
        a, b = total(ops[::2]), total(ops[1::2])
        # The two arms of the charge-split experiment. Keep and compare
        # every Y. The oracle can be called in one arm, reversibly.
        left = H[a]
        right = H[b] * H[d]
        assert np.array_equal(left, right)
        assert len(ops[::2]) == (len(ops)+1)//2
        # Remaining public correction is d.secret and the baseline sign.
        for baseline in [-1, 1]:
            extra = H[d, secret]*baseline
            measured = extra*H[N-1]*np.dot(left, right)/N
            truth = baseline * H[N-1 ^ secret] * H[secret, labels ^ d]
            assert np.array_equal(measured, truth)
            responses += N
        # Exercise every group shift with a branch-dependent phase.
        # An unmatched transformed output has zero correlation exactly.
        assert (H @ H[d])[d] == N
        assert np.count_nonzero(H @ H[d]) == 1
    print("orientations, signs", n, responses)


def physical():
    """Literal selected seeds. Require a full transversal by table parity.
    These equations specify no answer bits. Every mask used here vanishes
    on the free switch directions. Higher power positions are set to zero.
    """
    from correcting_unknown_triples_before_the_forced_sign import canon
    from crossing_the_public_switches_under_fresh_clause_checks import unpack
    from lifting_a_public_hash_to_four_site_switches import Lift, graph

    n = 4
    rng = Random(846161)
    t = old(n, rng)
    rec, edges = graph(t)
    lift = Lift(len(rec), edges)
    perm = list(range(1, lift.n+1))
    rng.shuffle(perm)
    # Use the private map only to produce the test, not to read the word.
    pairs = sorted(min(tuple(sorted((perm[a-1], perm[a]))) for a in ring)
                   for ring in lift.ports)
    nsites = lift.n
    rows = {canon(perm[abs(x)-1]*(1 if x > 0 else -1) for x in c)
            for c in lift.rows}
    del lift, perm
    g, chart, _ = unpack(rows)
    reader = Reader(g)
    forms, pack = handles(reader, True)
    assert forms == canonical(n)
    x = solve(reader.n, reader.equations)
    assert reader.accepts(x)
    full = reader.read(x)
    assert len(full) == len(t) and not g.subgraph(full).number_of_edges()
    modes = chart(full)
    coins = {root: rng.getrandbits(1) for root in sorted({v for v, _ in modes.values()})}
    word = [1] + [coins[modes[a][0]] ^ modes[a][1] for a in range(1, nsites+1)]
    assert all(any(word[abs(v)] == (v > 0) for v in c) for c in rows)
    bits1 = sum(v << j for j, v in enumerate(word))
    patterns = [(1 << a) ^ (1 << b) for a, b in pairs]
    for v, a in enumerate(patterns):
        assert parity(bits1 & a) == (v in full)
    active = [1 ^ total(patterns[v] for v in tab) for tab in reader.tables]
    assert all(not parity(bits1 & v) for v in active)
    active.append(1)  # changed constant row, dead at every choice
    assert any(parity(bits1 & v) for v in active)
    active.pop()
    slots = {pack(1 << i): group for i, group in enumerate(reader.unary)
             if pack(1 << i)}
    shift = [slots[1 << i] for i in range(n)]
    occupied = {j for pair in shift for j in pair}
    base = 1 ^ total(v for i, v in enumerate(patterns) if i not in occupied and rng.getrandbits(1))
    base_response = parity(base & bits1)
    outcomes = Counter()
    for s0 in range(1 << n):
        for diff in range(1 << n):
            hidden = s0, s0 ^ diff
            h = base ^ total(patterns[v] for i, pair in enumerate(shift)
                             for a, v in enumerate(pair) if hidden[a] >> i & 1)
            ops = price(n, diff)
            assert set(ops) <= forms and len(ops) <= 2
            pa = ops[0] if ops else 0
            pb = ops[1] if len(ops) > 1 else 0
            # The mask is a function of the unary assignment. Check every
            # coherent path of both alternatives, including unequal addresses.
            for z in (0, 1):
                ans = parity(h & bits1) ^ z
                for y in range(1 << n):
                    left = parity(y & pa)
                    marked = total((hidden[(y >> i) & 1] >> i) & 1 for i in range(n))
                    right = parity(y & pb) ^ marked ^ parity(diff & pack(x)) ^ base_response ^ z
                    assert left ^ right == ans
                outcomes[len(ops)] += 1
    print("actual sites, clauses, width, shift-cost counts", nsites, len(rows),
          len(active), sorted(outcomes.items()))
    assert outcomes == {0: 32, 1: 384, 2: 96}


def random_prefixes():
    # Finite row calculations below do not build the large ring print.
    rng = Random(4308953)
    for n in (256, 1024, 4096):
        # Keep the actual n+2 columns, including the two neutral ones.
        while True:
            A = [rng.getrandbits(n+2) for _ in range(n+2)]
            try:
                solve(n+2, [(a, 0) for a in A])
                break
            except AssertionError:
                pass
        r = [a >> 2 for a in A]
        assert all(any(x & (1 << i) and x & (1 << (i+1)) and x & ((1 << i)-1)
                       for x in A) for i in range(2, n+1))
        width = n.bit_length()-4
        while width:
            blocks = []
            for i in range(0, n, width):
                span = min(n-i, width)
                seen = {x >> i & ((1 << span)-1): x & ((1 << (i+span))-1)
                        for x in r}
                if len(seen) != 1 << span:
                    break
                blocks.append((i, span, seen))
            else:
                break
            width -= 1
        assert width
        peak = 0
        for _ in range(64):
            goal = left = rng.getrandbits(n)
            steps = []
            for i, span, lookup in reversed(blocks):
                z = left >> i
                assert z < 1 << span
                if z:
                    steps.append(lookup[z])
                    left ^= steps[-1]
            assert not left and total(steps) == goal
            peak = max(peak, len(steps))
        print("random row law", n, "block width, blocks, peak", width, len(blocks), peak)


if __name__ == '__main__':
    import sys
    metric()
    interference()
    random_prefixes()
    if '--print' in sys.argv:
        physical()
