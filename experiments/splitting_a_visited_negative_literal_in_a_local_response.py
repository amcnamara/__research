"""Width control in an actual circuit on the signed permission catalogue.

Names in the tested DAG are not supplemented by an unmasked AND of
the mandatory bits. Adding just its first partial product changes the
answer at width three.
"""

from collections import Counter
from itertools import combinations, permutations

import z3
from reading_the_same_sat_bit_between_two_different_cuts import (
    Gates,
    Graph,
    implies,
    words,
)

H = 4
M = H + 1
P = range(M)
Q = range(H)
N = 80
W = words(5)
A = [8 * j + 7 for j in Q]
Z = [8 * H + 8 * (i // 7) + i % 7 for i in range(M * 2)]
D = (1 << H) - 1
SIZE = 1 << (2 * M + H)
MASK = (1 << SIZE) - 1
BASE = W[0] ^ sum(1 << i for i in A)
assert not BASE & sum(1 << i for i in Z)
assert all((W[0] >> i) & 1 for i in A)


def physical(row):
    return BASE | sum(((row >> j) & 1) << i for j, i in enumerate(A + Z))


def build():
    d = Gates(N)
    m = d.all(d.var(i) ^ int(not (BASE >> i) & 1) for i in range(N) if i not in A + Z)
    # Feed one copy of an exact solver with the blank word inside the projection.
    virtual = [d.meet(m ^ 1, d.var(i)) for i in range(N)]
    old = d.any(d.all(virtual[i] for i in range(N) if w >> i & 1) for w in W)
    parts = []
    for c in Q:
        seen = bad = 0
        for i in P:
            at = d.all(d.var(Z[2 * i + j]) ^ (1 - ((c >> j) & 1)) for j in range(2))
            bad = d.join(bad, d.meet(seen, at))
            seen = d.join(seen, at)
        parts.append(d.all(d.meet(d.var(i), bad) for i in A))
    out = d.join(old, d.meet(m, d.any(parts)))
    g = Graph(d, out)
    x = [z3.Bool(f"permitted{i}") for i in range(N)]
    data = [z3.BoolVal(False), z3.BoolVal(True)]
    for u in x:
        data.extend([u, z3.Not(u)])
    actual = g.eval(data)
    target = z3.Or([z3.And([x[i] for i in range(N) if w >> i & 1]) for w in W])
    assert implies(z3.BoolVal(True), actual[out] == target)
    assert implies(actual[m], target == z3.And([x[i] for i in A]))
    for arm in parts:
        assert implies(z3.And(actual[m], actual[arm]), target)
    return d, g


def sequence(i):
    span = 1 << i
    return (MASK // ((1 << span) + 1)) << span


def pigeon(row, i):
    return (row >> (H + 2 * i)) & 3


def one_hot(rows):
    bits = bytearray(SIZE // 8)
    for j in rows:
        bits[j // 8] |= 1 << (j % 8)
    return int.from_bytes(bits, "little")


def domains():
    for i in Q:
        yield "required", i, [MASK ^ sequence(i), sequence(i)]
    for i in P:
        yield (
            "pigeon",
            i,
            [one_hot(j for j in range(SIZE) if pigeon(j, i) == c) for c in Q],
        )
    for c in Q:
        val = [sum((pigeon(j, i) == c) << i for i in P) for j in range(SIZE)]
        yield (
            "hole",
            c,
            [one_hot(j for j in range(SIZE) if val[j] == z) for z in range(1 << M)],
        )


def classify(g, table):
    # On all negative rows an individual query uses at most a marker,
    # a pigeon or a hole with one assigned pigeon. A guarded group need
    # be constant only while its designated hole has that one occupant.
    no = MASK ^ table[g.out]
    pools = list(domains())
    out = {}
    for k in g.labels:
        bits = table[k] & no
        if bits == 0 or bits == no:
            out[k] = ("fixed", None, [int(bits == no)])
            continue
        for kind, i, sets in pools:
            cells = [
                b & no if kind != "hole" or j.bit_count() == 1 else 0
                for j, b in enumerate(sets)
            ]
            if all((bits & b) in (0, b) for b in cells):
                out[k] = kind, i, [int(bits & b == b) for b in cells]
                break
        assert k in out, k
    return out


def respond(assigned, names):
    inv = {j: i for i, j in assigned.items()}
    assert len(inv) == len(assigned)
    response = {}
    for k, (kind, i, values) in names.items():
        if kind == "fixed":
            response[k] = values[0]
        elif kind == "required":
            response[k] = values[1]
        elif kind == "pigeon" and i in assigned:
            response[k] = values[assigned[i]]
        elif kind == "hole" and i in inv:
            response[k] = values[1 << inv[i]]
    return response


def audit(g, names, T):
    configs = extensions = negative = 0
    for t in range(H):
        for pigeons in combinations(P, t):
            for holes in permutations(Q, t):
                f = dict(zip(pigeons, holes, strict=True))
                reply = respond(f, names)
                assert reply[g.out] == 0
                configs += 1
                # Keep only pairs incident to a retained question. An
                # arbitrary unused pair extends both kinds of question.
                if t < H - 1:
                    for i in set(P) - set(pigeons):
                        for j in set(Q) - set(holes):
                            assert reply.items() <= respond(f | {i: j}, names).items()
                            extensions += 1
                other = min(set(Q) - set(holes))
                code = sum(f.get(i, other) << (H + 2 * i) for i in P)
                for missed in Q:
                    row = code | (D ^ (1 << missed))
                    # All but the omitted required bit may be requested.
                    # Every assigned pigeon and every held hole agree too.
                    assert (physical(row) >> (8 * missed)) & 255 == 0
                    assert all(
                        (T[k] >> row) & 1 == b
                        for k, b in reply.items()
                        if names[k][:2] != ("required", missed)
                    )
                    negative += 1
    print(
        "partial bijections, extensions, real NO comparisons",
        configs,
        extensions,
        negative,
    )


def adverse(g, T):
    yes = T[g.out]
    no = MASK ^ yes
    assert not no & sequence(0) & sequence(1) & sequence(2) & sequence(3)
    # One extra visible partial product now wins with only three
    # simultaneous observations. Two observations never suffice for this test.
    helper = sequence(0) & sequence(1)
    assert not no & (MASK ^ helper) & sequence(0) & sequence(1)
    assert not no & helper & sequence(2) & sequence(3)
    # Full two-window closure on all projected rows and the extra name.
    # With one pin its nonforced values propagate to another bit only
    # through an empty pair cell. Iterate to an exact fixed point.
    known = {sequence(i) for i in Q}
    labels = {T[k] for k in g.labels} | {helper}
    possible = {m for t in labels for m in (t, MASK ^ t) if no & m}
    while True:
        new = {m for m in possible if all(m & t & no for t in known)}
        forced = {m for m in new if MASK ^ m not in new}
        assert known <= forced
        if new == possible and forced == known:
            break
        known = forced
        possible = new
    assert helper in possible and MASK ^ helper in possible
    assert not any(MASK ^ m in known for m in known)
    assert all(t in possible or MASK ^ t in possible for t in labels)
    print("first losing capacity before and after one extra helper", 4, 3)


def main():
    d, g = build()
    data = [MASK if BASE >> i & 1 else 0 for i in range(N)]
    for j, i in enumerate(A + Z):
        data[i] = sequence(j)
    T = d.evaluate(data, MASK)
    assert T[g.out] == one_hot(i for i in range(SIZE) if i & D == D)
    names = classify(g, T)
    print(
        "signed DAG, named queries, projected words, projected YES",
        g.summary,
        Counter(t[0] for t in names.values()),
        SIZE,
        T[g.out].bit_count(),
    )
    audit(g, names, T)
    adverse(g, T)


if __name__ == "__main__":
    main()
