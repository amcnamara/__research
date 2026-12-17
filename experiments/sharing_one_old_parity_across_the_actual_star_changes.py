"""Use disjoint sets of signed mask positions on several changes at once."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from random import Random
from unittest.mock import patch

from probing_the_old_store_separately_at_each_changed_position import (
    flip,
    groups,
    incidence,
    key,
    late,
    old,
    parity,
    read,
)


def scan(rows, loops, sites):
    near = defaultdict(Counter)
    loops = set(loops)
    edges = set(sites) - loops
    for c in rows:
        raw = set(map(abs, c))
        meet = raw & loops
        if len(meet) == 1 and (other := raw & edges):
            (l,) = meet
            (v,) = other
            (j,) = raw - meet - other
            near[l, v][j] += 1
    out = {(l, l): l for l in loops}
    for v in edges:
        pair = tuple(sorted(i for i in loops if sorted(near[i, v].values()) == [2, 2]))
        assert len(pair) == 2 and pair not in out
        out[pair] = v
    assert len(out) == 36
    return out


def packs(loops, edges, diff, candidates):
    # Finite case: each visited group consists of a single site.
    support = {j for j, l in enumerate(loops) if diff[l] >> candidates[0] & 1}
    assert len(support) == 4
    goal = sum(1 << j for j in candidates)
    pieces = []
    for i in sorted(support):
        u = loops[i]
        assert diff[u] & goal == goal
        pieces.append({u})
        box = defaultdict(list)
        for j in set(range(len(loops))) - support:
            v = loops[j]
            name = edges[tuple(sorted((u, v)))]
            box[diff[name] & goal].append(name)
        for a in tuple(box):
            b = goal ^ a
            if a >= b:
                continue
            for s, t in zip(box[a], box[b]):
                pieces.append({s, t})
    assert len(set().union(*pieces)) == sum(map(len, pieces))
    for piece in pieces:
        pattern = 0
        for v in piece:
            pattern ^= diff[v]
        assert pattern & goal == goal
    return pieces


def basis(rows):
    pivots = {}
    for r in rows:
        while r:
            i = r.bit_length()
            if i in pivots:
                r ^= pivots[i]
            else:
                pivots[i] = r
                break
    return tuple(pivots[i] for i in sorted(pivots))


def store(x):
    # A nonlinear permutation of length 37. It is its own inverse.
    return x ^ sum(((x >> j) & (x >> (j + 1)) & 1) << (j + 2) for j in range(0, 36, 3))


def probe(p, y):
    # The ordered accesses depend on earlier answers. Cache repeated reads.
    log = {}

    def get(i):
        if i not in log:
            log[i] = y >> i & 1
        return log[i]

    out = 0
    for i in key.bits(p):
        out ^= get(i)
        if i % 3 == 2 and get(i - 2):
            out ^= get(i - 1)
    return out, tuple(log)


def frozen(p, y, sample):
    # Repeatedly find an attainable pair of first free reads and fix both.
    s = set(sample)
    _, path = probe(p, y)
    bank = set()
    for i in path:
        for x in (y, y ^ (1 << i)):
            t = probe(p, x)[1]
            for j in t[t.index(i) + 1 :]:
                bank.add((i, j))
    pairs = []
    while True:
        path = probe(p, y)[1]
        u = next((i for i in path if i in s), None)
        if u is None:
            break
        v = None
        for z in (y, y ^ (1 << u)):
            t = probe(p, z)[1]
            v = next((j for j in t[t.index(u) + 1 :] if j in s), None)
            if v is not None:
                break
        if v is None:
            break
        assert (u, v) in bank
        pairs.append((u, v))
        s.remove(u)
        s.remove(v)
    return s, pairs


def restriction_control():
    counts = Counter()
    for y in range(8):
        for p in range(1, 8):
            a, t = probe(p, y)
            assert a == parity(p & store(y))
            g = sum((probe(p, y ^ (1 << i))[0] ^ a) << i for i in range(3))
            for mask in range(8):
                s, pairs = frozen(p, y, key.bits(mask))
                final = sum(1 << v for v in s)
                counts[len(pairs)] += 1
                for z in range(8):
                    b, l = probe(p, y ^ (z & final))
                    assert len(set(l) & s) <= 1
                    assert a ^ b == parity(g & z & final)
                if len(set(t) & set(key.bits(mask))) <= 1 and pairs:
                    counts["off path"] += 1
    # Flip one input before looking for the second free query.
    assert probe(4, 0)[1] == (2, 0) and probe(4, 3)[0] == 1
    assert frozen(4, 0, [0, 1])[1] == [(0, 1)]
    assert counts["off path"] > 0
    print("restriction", counts, flush=True)


def check_gradients(loops, edges, pieces, parts, hit, y, sample):
    # A probe rule is fixed before selecting the proposal's toggled sites.
    # Compute one set of memory derivatives, with no knowledge of the initial vector.
    program = {}
    for block, p in zip(pieces, parts):
        for t in block:
            program[t] = p
    polys = [
        (i, j, program.get(edges[tuple(sorted((a, b)))], 0))
        for i, a in enumerate(loops)
        for j, b in enumerate(loops)
        if i <= j and ((hit >> i | hit >> j) & 1)
    ]
    gradients = {}
    for _, _, p in polys:
        f = probe(p, y)[0]
        gradients[p] = sum((f ^ probe(p, y ^ (1 << t))[0]) << t for t in sample)
    left = set(sample)
    for _, _, p in polys:
        left, _ = frozen(p, y, left)
    live = sum(1 << i for i in left)
    for _, _, p in polys:
        assert (gradients[p] & live).bit_count() <= 1
        for z in range(1 << len(left)):
            diff = sum(1 << j for i, j in enumerate(sorted(left)) if z >> i & 1)
            a, path = probe(p, y ^ diff)
            assert len(set(path) & left) <= 1 and a ^ probe(p, y)[0] == parity(
                diff & gradients[p]
            )

    def affine(v):
        s = 0
        for i, j, p in polys:
            if ((hit >> i & hit >> j) ^ (hit >> i & v >> j) ^ (v >> i & hit >> j)) & 1:
                s ^= gradients[p]
        return s & live

    base = affine(0)
    columns = [base ^ affine(1 << j) for j in range(8)]
    moments = Counter()
    for v in range(256):
        predicted = base
        for j in key.bits(v):
            predicted ^= columns[j]
        assert predicted == affine(v)
        moments[predicted] += 1
    r = len(basis(columns))
    assert set(moments.values()) == {256 >> r}
    return r


def readout(n, rows):
    # The only inputs are signed rows and their arity.
    names, B, clauses, diff = read(n, rows)
    loops = incidence(n, rows)
    sites = sorted(diff)
    edges = scan(rows, loops, sites)
    assert len(names) == 37 and len(clauses) == 222 and len(B) == 5
    v = [sum(((diff[t] >> i) & 1) << j for j, t in enumerate(loops)) for i in range(32)]
    queries, index, _ = groups(v, B)
    vectors = [
        sum(((diff[t] >> i) & 1) << j for j, t in enumerate(sites)) for i in range(32)
    ]
    assert len(set(vectors)) == 32
    # The checker changes the 222 old clauses to visit each key.
    original = old.restore(clauses)
    packed = key.right_inverse(names, B)
    enc = []
    for j in range(32):
        word = sum((packed[t] >> j & 1) << i for i, t in enumerate(names))
        adjusted = flip(clauses, original ^ word)
        assert key.key(word, B) == j and all(
            any(old.early.bit(word, l) for l in c) for c in adjusted
        )
        enc.append(store(old.restore(adjusted)))
    gains = [0] * 32
    fake = [0] * 32
    hist = Counter()
    ranks = Counter()
    highest = 0
    for label in range(8):
        target = [j for j in range(32) if index[j] == label]
        pieces = packs(loops, edges, diff, target)
        hist[len(pieces)] += 1
        supp = basis(vectors[j] for j in target)
        for j in range(32):
            # The fair mask orthogonal to target span randomizes exactly these other keys.
            assert (basis((*supp, vectors[j])) == supp) == (j in target)
        for u in range(8):
            q = 0
            for i in key.bits(u):
                q ^= queries[i]
            p = 0
            for i in key.bits(q):
                p ^= B[i]
            loc = list(key.bits(p))
            parts = [
                sum(1 << i for i in loc[j :: len(pieces)]) for j in range(len(pieces))
            ]
            assert sum(parts) == p
            if u:
                sample = Random(127 * u + label).sample(range(37), 8)
                for hit in sorted(set(v)):
                    ranks[
                        check_gradients(
                            loops, edges, pieces, parts, hit, enc[u], sample
                        )
                    ] += 1
            for real, y in enumerate(enc):
                # Simulate all relevant physical output bits using the shared selection.
                code = [(0, ()) for _ in sites]
                for num, (block, part) in enumerate(zip(pieces, parts)):
                    for position in block:
                        value, path = probe(part, y)
                        if num == 0:
                            value ^= 1 ^ parity(q & target[0])
                        code[sites.index(position)] = (value, path)
                        highest = max(highest, len(path))
                signed = sum(value << i for i, (value, _) in enumerate(code))
                for trial in target:
                    reward = 2 * parity(signed & vectors[trial]) - 1
                    assert reward == 1 - 2 * parity(q & (real ^ trial))
                    fake[real] += reward
                    if real == trial:
                        gains[real] += reward
    print(
        "gradient ranks", ranks, "latent checks", 256 * sum(ranks.values()), flush=True
    )
    assert set(gains) == {8} and set(fake) == {32}
    live = F(1, 2) + F(8, 2 * 64)
    matched = F(1, 2) + F(32, 2 * 64 * 32)
    print(
        "sets per label",
        hist,
        "peak adaptive probes",
        highest,
        "true",
        live,
        "matched",
        matched,
        "gap",
        live - matched,
        flush=True,
    )
    assert (live, matched, live - matched) == (F(9, 16), F(65, 128), F(7, 128))
    return names, B, original, vectors, sites


def signed():
    C, x = old.plant(0)
    data = old.source(C, x, 713)
    with patch.object(late, "PAD", old.PAD):
        circuit, w = late.circuit(400, source=lambda: data)
    n, rows = circuit.full()
    expected = circuit.pair(w)
    del circuit
    permutation, R = late.rename(n, rows, Random(847))
    del rows
    print("signed", n, len(R), flush=True)
    names, B, original, vectors, sites = readout(n, R)
    a, b = [late.relabel(i, permutation) for i in expected]
    assert late.satisfied(R, a, b)
    assert sum(((a >> (t - 1)) & 1) << i for i, t in enumerate(names)) == original
    v = vectors[key.key(original, B)]
    assert a ^ b == sum(1 << (sites[i] - 1) for i in key.bits(v))


if __name__ == "__main__":
    import sys

    restriction_control()
    if "--signed" in sys.argv:
        signed()
