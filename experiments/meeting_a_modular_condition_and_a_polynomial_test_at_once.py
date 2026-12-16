"""Two sharp counts of graph changes and a trace through shared counters.

Every unused signed permission is one. Reading a counter uses the original
permission address. Erasing all permissions on a spare triple makes an
actual NO even if just one wire at that triple is connected to a counter.
"""

from collections import Counter
from itertools import product
from math import comb

from check_binary_rank_selectors_on_both_affine_sat_restrictions import (
    decode_corner,
    permission_index,
)
from reading_a_sat_word_from_a_short_negative_support import Gates
from two_buffers_for_an_affine_condition_on_disjoint_sat_blocks import (
    pairs,
    vertex,
    weights,
)
from two_genuine_negative_rows_for_a_whole_sat_proof import Permissions

B, R = 35, 7
V = 12 * B + 3 * R


def index(*c):
    i = permission_index(V, c)
    assert decode_corner(V, i) == tuple(sorted(c, key=abs))
    return i


def block(b):
    edges = []
    for i, j in pairs:
        edges.append(
            [
                index(-vertex(b, i, a), -vertex(b, j, a), s * vertex(b, i, (a + 1) % 3))
                for a, s in product(range(3), (-1, 1))
            ]
        )
    return edges


def sample():
    base = {
        index(*(vertex(b, i, a) for a in range(3)))
        for b, i in product(range(B), range(4))
    }
    G = [block(b) for b in range(B)]
    points = [edges[0][0] for edges in G]
    assert pairs[0] == (0, 1)
    S = []
    for b in range(R):
        j = index(*(12 * B + 3 * b + i + 1 for i in range(3)))
        S.append(set(range(j // 8 * 8, j // 8 * 8 + 8)))
    x = set(base)
    y = set(base)
    for b, E in enumerate(G):
        for (i, j), rows in zip(pairs, E, strict=True):
            # Labels (0,1,1,1) first, (0,0,0,0) afterwards.
            if b < 17 and i == 0:
                x.update(rows)
                y.update(rows)
            elif b >= 17:
                y.update(rows)
    assert x < y
    assert len(base.union(*S, *(e for E in G for e in E))) == len(base) + R * 8 + 36 * B
    return x, y, points, S


def count_changes():
    def passes(removed, inserted):
        w = removed + inserted
        return (17 - removed + inserted) % 6 == 5 and (w - 1) * (w - 2) % 5 != 0

    assert passes(0, 0)
    # Group all sublists of complete block changes by their weights.
    masks = [
        sum(comb(m, j) for j in range(m + 1) if passes(j * remove, j * (1 - remove)))
        for m, remove in [(17, 1), (18, 0)]
    ]
    assert masks == [1, 2] and passes(0, 18)
    print("retained masks and insertion masks", masks, "among", 2**17, 2**18)
    # Directly check all 6^6 linear tests of one complete tripartite
    # graph (unused labels allowed). Its private quotient can also
    # have order two or three, included via the subgroup embeddings.
    peak = 0
    for a in product(range(6), repeat=6):
        if not any(a):
            continue
        law = Counter()
        for g, w in weights.items():
            law[sum(c for j, c in enumerate(a) if g >> j & 1) % 6] += w
        peak = max(peak, max(law.values()))
        # Twice the squared Fourier numerator via twice the cosine
        # of an integer multiple of pi/3. Check every marked edge.
        C = [2, 1, -1, -2, -1, 1]
        norm2 = sum(u * w * C[i - j] for i, u in law.items() for j, w in law.items())
        charge = 2 - min(C[i] for i in a)
        assert norm2 * 240**2 <= 2 * 81**2 * (240 - charge) ** 2
    assert peak <= 3**4 - 3**2
    print("largest atom of nonconstant aggregate", peak, "of", 3**4)


def mixed_blocks():
    # Each of the four blocks generates the entire group, so there
    # is no private quotient. Distinct marked edges give e_0,...,e_3.
    whole = Counter({(0,) * 4: 1})
    for b in range(4):
        atom = Counter()
        for z, w in weights.items():
            x = [(z >> i) & 1 for i in range(6)]
            v = tuple((x[(i - b) % 4] + x[4] + (1 + i) * x[5]) % 6 for i in range(4))
            atom[v] += w
        T = Counter()
        for v, w in whole.items():
            for u, k in atom.items():
                T[tuple((i + j) % 6 for i, j in zip(v, u, strict=True))] += k * w
        whole = T
    assert sum(whole.values()) == 81**4
    peak = max(whole.values())
    assert peak * 120**4 <= 119**4 * 81**4
    print("mixed support, largest atom, total", len(whole), peak, sum(whole.values()))


def counter(D, wires, h):
    states = [1] + [0] * (h - 1)
    for bit in wires:
        states = [D.mux(bit, states[(i - 1) % h], states[i]) for i in range(h)]
    return states


def check():
    x, y, points, S = sample()
    P = Permissions(V)
    P.check(x, True)
    P.check(y, False)
    for i in range(17, B):
        P.check(x.union(*block(i)), False)

    # Only store the two polarities of wires actually read.
    addresses = points + [min(row) for row in S]
    D = Gates(len(addresses))
    seen = [w ^ 1 for w in D.X]
    total = counter(D, seen, 6)
    change = counter(D, [w ^ int(j < 17) for j, w in enumerate(seen)], 5)
    H = D.both(total[5], D.any(change[i] for i in (0, 3, 4)))
    M = D.all(D.X[B:])
    branch = D.both(H, M)
    root = D.either(branch, branch ^ 1)

    # Six or five complete spare deletions can preserve one counter
    # without preserving the other. No promise on the resulting label
    # of the combined test is used to justify the internal signals.
    choices = [(), *[(i,) for i in range(R)], tuple(range(6)), tuple(range(5))]
    rows = [x, y] + [x.union(*(S[i] for i in A)) for A in choices if A]
    for row in rows[2:]:
        P.check(row, False)
    table = D.evaluate([[int(i not in row) for i in addresses] for row in rows])
    assert table[H] & 3 == 3 and table[branch] & 3 == 3
    assert table[root] == 2 ** len(rows) - 1
    visited = D.reachable(root, table)
    signatures = [a >> 1 for a, b in zip(table, visited, strict=True) if b]
    assert all(signatures) and any(not (s & 1) for s in signatures)
    assert any(s == 1 for s in signatures)
    best = None
    for s in range(1, 2 ** (len(rows) - 1)):
        if (best is None or s.bit_count() < best.bit_count()) and all(
            s & t for t in signatures
        ):
            best = s
    assert best is not None
    print("permissions, required at endpoints", 8 * comb(V, 3), len(x), len(y))
    print(
        "binary gates charged, reachable, visited at first input",
        2 * len(D.left),
        sum(D.reachable(root)),
        sum(visited),
    )
    print("minimum from fixed pool, mask", best.bit_count(), best)


if __name__ == "__main__":
    count_changes()
    mixed_blocks()
    check()
