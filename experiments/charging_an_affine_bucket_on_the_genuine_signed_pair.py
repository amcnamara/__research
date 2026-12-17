"""Fresh-row affine restrictions versus a reused answer on the signed power test.

The address score gets the generator data and the candidate address.  Only
the verifier gets the old word.  Small exhaustive tables test identities,
not the large-parameter promises.  Use --full for two actual physical pairs.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import product
from random import Random

from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    H, X, chord, circuit, high, parity, relabel, rename, satisfied,
)
from reading_a_free_suffix_after_the_hidden_odd_powers import (
    B, PAD, bit, make_source, ternary,
)


def answer(q, x):
    return parity(q & (2 * x + 1))


def gap(state, q, x):
    """Sign on true minus the uniform mean for this one row."""
    image = {answer(q, v) for v in state}
    return 2 * int(answer(q, x) in image) - len(image)


def partitions(n):
    """All parallel classes in n dimensions, including points and whole."""
    cube = range(1 << n)
    spaces = {frozenset({0})}
    for a in cube:
        spaces.update({U | {u ^ a for u in U} for U in spaces})
    return [{frozenset(v ^ a for v in U) for a in cube} for U in spaces]


def audit(n):
    cube = range(1 << n)
    rows = range(2 << n)
    parts = partitions(n)
    count = 0
    for part in parts:
        hits = [0] * len(cube)
        for U in part:
            count += 1
            # Every payload, including all outside this restriction.
            for v in cube:
                cols = [gap(U, q, v) for q in rows]
                signed = F(sum(cols), len(rows))
                assert signed == F(v in U, len(U))
                hits[v] += signed
            # Two independent rows.  Their linear parts give all ranks.
            g = 0
            for p, q in product(cube, repeat=2):
                image = {(parity(p & x), parity(q & x)) for x in U}
                g += 4 - len(image)
            actual = F(g, 2 * len(cube)**2)
            assert F(3, len(U)+1) <= actual <= F(3, len(U))
        assert set(hits) == {F(len(part), len(cube))}
    print("directions, affine sets, payloads", len(parts), count, len(cube))
    return len(parts), count


def terminal(n, extra):
    """Exact state probabilities. True labels keep x, fake ones need not."""
    N = 1 << n
    cube, rows = range(N), range(2 * N)
    x = 9
    laws = [{frozenset(cube): 1} for _ in range(2)]
    denom = 1
    for step in range(n + extra + 1):
        signed = []
        for i, law in enumerate(laws):
            total = 0
            nxt = {}
            for U, weight in law.items():
                for q in rows:
                    total += weight * gap(U, q, x)
                    V = frozenset(v for v in U if answer(q, v))
                    # Ignore redundant answers on both arms, even if inconsistent.
                    if not V or len(V) == len(U):
                        children = U, U
                    elif not i:
                        children = (V if answer(q, x) else U - V,) * 2
                    else:
                        children = V, U - V
                    for W in children:
                        nxt[W] = nxt.get(W, 0) + weight
            signed.append(F(total, denom * len(rows)))
            assert sum(nxt.values()) == denom * len(rows) * 2
            laws[i] = nxt
        assert signed[1] == F(1, N)
        denom *= len(rows) * 2
    assert signed[0] >= 1 - F(1, 2**extra)
    print("prefixes", step, "planted / uniform", *signed)


def root_characters():
    # A cut on the eight public diagonal names in the generator's order.
    changes = [chord(high(H, word)) for word in X]
    m = next(m for m in range(256)
             if all(parity(m & v) != z & 1 for z, v in enumerate(changes)))
    assert m == 22
    return m


def reused(n):
    """Matched comparison when the restriction equation IS the measured bit."""
    m = root_characters()
    changes = [chord(high(H, word)) for word in X]
    for x in range(1 << n):
        hit, miss = [], []
        for q in range(2 << n):
            z = answer(q, x)
            for b in (0, 1):
                # The sign is multiplied by a known weight, not a promised cut.
                values = [(-1)**(1 + b + parity(m & v)) for v in changes]
                actual = values[z]
                assert sum(values) == 0
                kept = [v for j, v in enumerate(values) if j & 1 == b]
                if b == z:
                    assert sum(kept) == len(kept) * actual
                    hit.append(actual)
                else:
                    miss.append(actual)
        assert set(hit) == {1} and set(miss) == {-1}
        assert sum(hit + miss) == 0
    print("reused, signed on hits / misses, total, within eligible", 1, -1, 0, 0)


def source_for(q, b, old):
    # q is a two-site linear mask. Print the same equation in the old F.
    rng = Random(504)
    delta = q
    for _ in range(5):
        delta ^= rng.randrange(32)
    rows, true, val, last = make_source(old, first_row_delta=delta)
    i, j = [9+B+r for r in range(4) if q >> (1+r) & 1]
    for u, v in product(range(2), repeat=2):
        if u ^ v != b:
            rows.extend(ternary((i * (-1)**u, j * (-1)**v), PAD))
    assert val & 1 == answer(q, old)
    assert all(any(bit(true, a) for a in row) for row in rows) == (val & 1 == b)
    return rows, true, val, last


def physical(q, b):
    old = 9
    # The original four pins are unchanged.  Only the matching arm can live.
    for trial in (0, 1):
        check = source_for(q, trial, old)
        assert (check[2] & 1 == trial) == (trial == b)
    source = source_for(q, b, old)
    printer, true = circuit(400, source=lambda: source)
    n, rows = printer.full()
    names, signed = rename(n, rows, Random(847 + q))
    # Only generator data in the cut, no output of pair() or value of x.
    mask = root_characters()
    physical_mask = sum(1 << (abs(names[printer.tags[i, i]]) - 1)
                        for i in range(8) if mask >> i & 1)
    a, c = (relabel(v, names) for v in printer.pair(true))
    assert satisfied(signed, a, c)
    observed = parity((a ^ c) & physical_mask)
    assert observed == 1 ^ b
    print("verified", q, b, n, len(signed), "separated", observed, flush=True)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--full", action="store_true")
    assert audit(4) == (67, 307)
    terminal(4, 4)
    reused(4)
    if parser.parse_args().full:
        physical(6, 1)
        physical(12, 0)
