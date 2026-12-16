"""Two-sided witness stability and its limits on public signed instances.

The graph of the table is printed, so the direct search need not use any
later copy. The asymptotic oracle construction uses one opaque gate here
instead. In the printed control the entire four-bit table is recoverable.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from types import SimpleNamespace

from testing_public_index_bits_in_signed_pruning import (
    extend, parity, parity_function, parse, public_rows, read_source,
    signed_body, solutions, verify,
)


def word(i, g):
    return 2*i + (g >> i & 1)


@lru_cache(None)
def body(g):
    # One clause forbids the wrong label at each of four addresses.
    def exclude(x):
        return tuple((-j if x >> (j-1) & 1 else j) for j in (1, 2, 3))
    return signed_body(tuple(exclude(1 ^ word(i, g)) for i in range(4)))


@lru_cache(None)
def read(g, allowed, sign, mask=2):
    p = body(g)
    row = parity_function(lambda x: (x not in allowed))
    history = p.history(1, 4, [row] + [0]*(p.q-2), mask, sign)
    trials = public_rows(p, None, history)
    blank = SimpleNamespace(**{k: getattr(p, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    _, eqs, pins, probe = parse(blank, trials)
    source = read_source(blank, trials[1])
    assert source == set(p.source) and eqs == (row,)
    assert pins == history and probe == mask
    found = set()
    feasible = {}
    for w in solutions(source, 7):
        x = w & 7
        assert extend(x) == w
        found.add(x)
        if not parity(eqs[0] & (1+2*w)):
            feasible[x] = parity(probe & (1+2*w)) ^ pins[-1]
    assert found == {word(i, g) for i in range(4)}
    assert set(feasible) == set(allowed) & found
    # When the same trial has multiple words, order first by the raw
    # low three bits, then all remaining bits. 8 is an empty sentinel.
    return min(feasible, default=8), frozenset(feasible.values())


@lru_cache(None)
def check_lifts(g, allowed, sign):
    p = body(g)
    row = parity_function(lambda x: x not in allowed)
    pins = p.history(1, 4, [row] + [0]*(p.q-2), 2, sign)
    trials = public_rows(p, None, pins)
    first, values = read(g, allowed, sign)
    available = set()
    for x in range(8):
        w = extend(x)
        for label in range(2):
            correct = (x == word(x >> 1, g) and x in allowed and
                       label == ((x & 1) ^ sign))
            valid = verify(p, pins, label, trials[label],
                           p.complete(pins, label, [w]))
            assert valid == correct
            if valid:
                available.add((x, label))
    assert min((x for x, _ in available), default=8) == first
    assert {b for _, b in available} == set(values)


def prompts(prefix):
    if not prefix:
        return (1, 3, 5, 7)
    if len(prefix) == 1:
        if prefix[0] == 8:
            return tuple(range(8))
        a = ((prefix[0] >> 1)+1) % 4
        return (2*a, 2*a+1)
    # Make the final admissible interval depend on the entire history.
    a = sum(prefix) % 4
    return tuple(x for x in range(8) if (x-a) % 8 < 3)


def trace(g, sign, physical):
    replies, visited = [], set()
    while len(replies) < 3:
        allowed = prompts(replies)
        x, _ = read(g, allowed, sign)
        if physical:
            check_lifts(g, allowed, sign)
        if x < 8:
            visited.add(x >> 1)
        replies.append(x)
    return tuple(replies), visited


def finite_change():
    # Marginally uniform on the changed row given either endpoint.
    stats = Counter()
    for sign in (0, 1):
        live = [trace(g, sign, True) for g in range(16)]
        for g, i, bit in product(range(16), range(4), range(2)):
            fake = g ^ ((((g >> i) & 1) ^ bit) << i)
            a, sa = live[g]
            b, sb = live[fake]
            l, r = i in sa, i in sb
            stats['all'] += 1
            stats['left'] += l
            stats['right'] += r
            if a != b:
                first = next(j for j in range(3) if a[j] != b[j])
                stats['changed', first] += 1
                stats['old misses'] += not l
                stats['new misses'] += not r
                assert l or r
                # Even the side whose earlier legal response disappears
                # is determined by comparing the two candidate ranks.
                if a[first] < b[first]:
                    assert a[first] >> 1 == i
                else:
                    assert b[first] >> 1 == i
            for j in range(3):
                if i == (a[j] >> 1):
                    stats['old slot', j] += 1
            # The feedback run actually sees later-copy answers. On a
            # changed active word the verifier catches a false witness.
            rec = []
            for j in range(3):
                allowed = prompts(rec)
                x, _ = read(fake, allowed, sign)
                if x != 8 and x != word(x >> 1, g):
                    stats['rejected copy'] += 1
                    break
                rec.append(x)
            if a == b:
                assert tuple(rec) == a
    assert stats['left'] == stats['right'] <= 3*stats['all']//4
    assert stats['old misses'] == stats['new misses'] > 0
    assert [stats['changed', j] for j in range(3)] == [60, 28, 8]
    assert stats['rejected copy'] == 78 and check_lifts.cache_info().misses == 96
    print("two signs", stats, "signed questions", check_lifts.cache_info().misses,
          "names", body(0).n, "active clauses", len(body(0).base))


def directed_change():
    # The rows of the graph are the public addresses. If the copied row
    # is itself revealed, the same refresh fraction has no protective
    # value. This control also checks direct search on singleton buckets.
    total, fixed, guided = 0, 0, 0
    for g, i, sign in product(range(16), range(4), range(2)):
        copy = g ^ (1 << i)
        for j in range(4):
            q = (2*j, 2*j+1)
            here, bits = read(g, q, sign)
            there, other = read(copy, q, sign)
            assert here == word(j, g) and there == word(j, copy)
            assert len(bits) == len(other) == 1
            assert (bits != other) == (i == j)
            if j == i:
                guided += bits != other
            fixed += bits != other
            total += 1
    assert fixed == guided == total//4
    print("one flip", fixed, "/", total, "targeting its address", guided, "/", total//4)


def loss_ratio():
    # In a single query return the first of m rare hits, or none.
    # Re-draw exactly one uniformly selected cell. Count over an alphabet
    # of size a, with just one symbol constituting a hit.
    for a, m in ((2, 4), (3, 5), (16, 64), (128, 2048)):
        total = m * a**(m+1)
        changed = sum(2*(a-1) * (a-1)**i * a**(m-1-i) for i in range(m))
        seen = a * (a**m - (a-1)**m)
        assert a*changed == 2*(a-1)*seen
        if m <= 5:
            def first(v):
                return next((j for j, x in enumerate(v) if x == 0), m)
            census = sum(first(v) != first(v[:i]+(b,)+v[i+1:])
                         for v in product(range(a), repeat=m)
                         for i in range(m) for b in range(a))
            assert census == changed
        print("rare hits", a, m, "ratio to width one", m*changed/total)


if __name__ == "__main__":
    finite_change()
    directed_change()
    loss_ratio()
