"""One fixed bit of the real Raw.transmit selects a five-input function.

Charge every field between the two ends. There is no source hash or
storage across calls. Only use this wire calculation at a matching.
"""

from itertools import product
from math import comb

from reading_one_bit_from_the_current_signed_pair_bank import (
    ZERO,
    Choice,
    documents,
    pack,
    pieces,
    run,
    satisfies,
    terminal,
)


def progression(n, f):
    return n * f(0) + comb(n, 2) * (f(1) - f(0))


def base_wire(e):
    k, b, m = e.k, 2 * e.N, e.rows + 2 * e.N
    n, cost = raw_cost(k, b, m)
    assert e.W == n + 2 * (e.l - 1)
    return cost


def raw_cost(k, b, m):
    # k columns per band, three bands per row, B physical columns in all.
    B = 3 * k * m
    n = 108 * B
    P = B - 5 * b * m

    # Value zero at every upper pin would give 108*i+69 in column i.
    # In each A track the adjacent nonzero pair costs nine less.
    # Remove the five gaps per triple of tracks.
    def all_gaps(i, j):
        start = 3 * k * i + 5 + 18 * j
        return sum(108 * (start + u) + 69 for u in (8, 9, k + 7, k + 8, 2 * k + 8))

    lost = progression(m, lambda i: progression(b, lambda j: all_gaps(i, j)))
    pins = 108 * comb(B, 2) + 69 * B - 9 * b * m - lost
    # Shell has five uses per name. Force puts each pinned name and
    # both new padding names in all four clauses of its quartet.
    total = 5 * comb(n, 2) + 4 * (pins + 2 * P * n + comb(2 * P, 2))
    return n + 2 * P, n + 2 * P + 2 + 11 * (180 * B + 4 * P) + total


def location(e, i, j, x, y):
    a, b = 2 * (e.H + i), 2 * (e.H + j)
    if x != y:
        a, b = b, e.N + a
    return e.tap(a, b, 2 * y)


def wire(e, history, triples=()):
    H, l, w = e.H, e.l, e.W + 2 * len(history)
    E, I = comb(H, 2), comb(H, 3)
    J = 2 * I + E
    slots = {v for i, j, _, _ in history for v in (i, j)}
    d = len(history)
    assert len(slots) == 2 * d - len(triples)
    assert all(0 <= i < j < H for i, j, _, _ in history)
    # Every pair except a written one is full. No vertex peels at zero.
    M = E - d - len(triples)
    fixed = sum(i + j for i, j, _, _ in history)
    # A three-site increasing path also removes its two ends.
    # triples lists those additional pairs, with no actual bans on them.
    pair = I + J - fixed - sum(i + j for i, j in triples)
    turns = 1 + 5 * d + fixed
    shelf = 1 + pair + (8 * H + 28) * M
    graph = 1 + pair + 3 * M
    release = 1 + progression(l, lambda j: e.tap(4 * j, 4 * j + 2, 0) + 2)
    target = 1 + progression(H, lambda j: e.tap(2 * (H + j), 2 * (H + j) + 1, 1) + 2)
    signs = 1 + 6 * d + fixed + sum(location(e, *ban) for ban in history)

    def all4(i, j):
        return sum(
            i + j + 6 + location(e, i, j, x, y) for x, y in product((0, 1), repeat=2)
        )

    stock = (
        1
        + all4(0, 0) * E
        + (all4(1, 0) - all4(0, 0)) * I
        + (all4(0, 1) - all4(0, 0)) * J
    )
    examples = 1 + 4 * (l * (pair + M * (2 * H + 2 * w + 8)) + M * comb(l, 2))
    return (
        H
        + 1
        + turns
        + shelf
        + graph
        + base_wire(e)
        + release
        + target
        + signs
        + stock
        + examples
    )


def across(e, h, q):
    # Locate the bit in the *old* prefix without knowing its intended address.
    pos = wire(e, h) - 1 - q - (e.H + 1)
    for i, j, x, y in h:
        size = i + j + 5
        if 0 <= pos < size:
            assert pos in (size - 2, size - 1)
            return (x, y)[pos - size + 2]
        pos -= size
    raise AssertionError(q)


def choose(j):
    a, b, s, x, y = (j >> i & 1 for i in range(5))
    return 1 ^ x ^ y if s else a ^ b


def program(K):
    assert K >= 3
    p, labels, spans, [(left, a, b), (mid, c, d)] = pieces(K, K - 3)
    right = 3 * K - 1
    n = 3 * K
    L = 21 * K + 42
    tab = len(p.calls)
    for j in range(32):
        # Unused flag sites at the first two units.
        u = n + 2 + j
        v = n + 15 * K + 1 + 34 - j
        assert v + u + 5 == L
        assert labels.pop(u) == labels.pop(v) == ZERO
        chunk = [(u, ZERO), (v, Choice(None, choose(j)))]
        spans.append(chunk)
        p.edge(*chunk)
        if not j:
            pointer = p.front - 1
    # Earlier controls used by the K-3 trial probes would have
    # varying locations. Balance each with its opposite, same gap.
    for j in range(2 * (K - 3)):
        key = spans[j][0][1]
        block = [(p.site(), ~key), (p.site(), ZERO)]
        spans.append(block)
        p.edge(*block)

    def pair(x, y):
        block = [(p.site(), ~x), (p.site(), y)]
        spans.append(block)
        p.edge(*block)

    for j, key in enumerate((a, b, d, labels[right - 2], labels[right - 1])):
        for _ in range((L // 3) << j):
            pair(key, key)

    # Baseline uses all input switches zero with history copies resolved.
    # Members of each balanced pair have distinct labels but equal gaps.
    prefix = [(o.left, o.right, *o.if_zero) for o in p.calls]
    # if_zero means the decoded underlying switch is zero, even on rereads.
    q = wire(p.end, prefix) - 1 - pointer
    assert q > 2 * (p.end.W + 2 * len(prefix))
    response = Choice(("across", len(prefix), q))
    pair(ZERO, response)
    spans.extend([[(left, response)], [(mid, c)], [(right, response)]])
    p.assemble(labels, spans)
    assert p.turns == p.H - 1
    return p, tab, len(prefix), q


def verify(K, inputs):
    p, tab, turn, offset = program(K)
    count = 0
    shifted = set()
    for s in inputs:
        n, rows = documents(s)
        H, C = pack(n, rows)
        assert H == p.H
        h, cost = run(p, C, across=across)
        assert cost["across"] == 1 and cost["trial"] == K - 3
        bits = (*s[-3], s[-2][1], *s[-1])
        addr = sum(x << i for i, x in enumerate(bits))
        assert h[turn][-1] == h[tab + addr][-1] == choose(addr)
        shifted.add(wire(p.end, h[:turn]) - offset)
        w = terminal(p, h)
        # Take the correct threshold on the last three marks.
        switch = False
        for i in p.path:
            if i < n and i >= n - 7 and i % 3 == 2:
                need = s[i // 3][0] ^ s[i // 3][1]
                if w[i] != need:
                    switch = True
            if switch:
                w[i] ^= 1
        assert all((w[i], w[j]) != (a, b) for i, j, a, b in h)
        assert satisfies(C, w) and satisfies(rows, w)
        dead = pack(*documents(s, True))[1]
        assert run(p, dead, across=across) == (h, cost)
        assert not satisfies(dead, w)
        count += 1
    print(
        K,
        p.turns,
        "probe",
        turn,
        offset,
        "live",
        count,
        "locations",
        len(shifted),
        "cost",
        cost,
        flush=True,
    )
    assert len(shifted) == 32


def subset(K):
    for j in range(32):
        bits = [j >> i & 1 for i in range(5)]
        extra = [((i ^ j) & 1, ((i + j) // 2) & 1) for i in range(K - 3)]
        yield (*extra, tuple(bits[:2]), (j % 2, bits[2]), tuple(bits[3:]))


if __name__ == "__main__":
    verify(3, product(product((0, 1), repeat=2), repeat=3))
    for K in (4, 9):
        verify(K, subset(K))
