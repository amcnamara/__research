"""A legal return saves a whole Hall run on two unpinned side-three blocks.

No SAT solver is used to check the witness. Byte order is increasing reduced
mask on the first block, then on the second. Positive bytes 1..63 name the
four vertices in A and signed negatives name four in B. Zero means neither.
"""

from base64 import b64decode
from collections import Counter
from functools import reduce
from hashlib import sha256
from itertools import combinations, product
from zlib import decompress

from check_companion_deletions_at_the_side_four_hall_punctures import edges, prices
from check_hall_runs_on_ordered_triangular_blocks import canonical, is_clique, worst_chain
from hall_runs_on_ordered_triangular_blocks import submasks


F = 511
PAIR = (1 << 18)-1
SQUARE = 27
CYCLE = (0, 1, 4, 3)
RAW = decompress(b64decode(
    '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'))
assert sha256(RAW).hexdigest() == 'd463225caf11382545ec9cc261babb7cca12884bb6b1284016ca872a01792830'


def local_laws():
    need = {w: sum(1 << (3*i+j) for i, j in product(range(3), repeat=2)
                   if w >> i & 1 and w >> (j+3) & 1)
            for w in range(64) if w.bit_count() == 4}
    menu, p = prices(need, 9)
    assert len(need) == 15 and p[F] == 5 and need[27] == SQUARE
    assert all(p[g] >= p[g ^ e] for g in range(512) for e in edges(g))
    cores = {}
    for i in range(9):
        g = F ^ (1 << i)
        assert p[g] == 4
        fav = 63 ^ (1 << (i//3)) ^ (1 << (3+i%3))
        assert set.intersection(*(menu[h] for h in submasks(g) if p[h] == 4)) == {fav}
        cores[g] = fav
    assert len(set(cores.values())) == 9

    def aligned(e, f):
        a, b = e.bit_length()-1, f.bit_length()-1
        return a//3 == b//3 or a%3 == b%3

    for e, f in combinations(edges(F), 2):
        assert p[F ^ e ^ f] == (4 if aligned(e, f) else 3)
    for w in menu[F]:
        assert any(aligned(e, f) for e, f in combinations(edges(need[w]), 2))
    print('Full game price, local rectangles, distinct favorites', p[F], len(need), len(cores))
    return need, menu, p


def residual(need, menu):
    reduced = [reduce(int.__or__, (need[w] for w in m), 0) for m in menu]
    assert all(menu[g] == menu[y] and not y & ~g for g, y in enumerate(reduced))
    assert all(not reduced[g ^ e] & ~reduced[g] for g in range(512) for e in edges(g))
    axis = sorted({reduced[g] for g in range(512) if g & SQUARE != SQUARE})
    assert len(axis) == 122
    choices = dict(zip(product(axis, repeat=2),
                       (x if x < 128 else x-256 for x in RAW), strict=True))
    for (a, b), w in choices.items():
        assert w in menu[a] or -w in menu[b] or (w == 0 and not menu[a] and not menu[b])
    return reduced, choices


def stripe(selected, ranks):
    """The two alternating rows that prevent a common high label."""
    punctures = [F ^ (1 << e) for e in CYCLE]
    pairs = [g & punctures[(j+1)%4] for j, g in enumerate(punctures)]
    cap = [(9, 9, 9, 9), (9, 9, 9, 9), (9, 9, 9, 9), (9, 9, 9, 9)]
    answers = [(54, 54, 54, 54), (54, 45, 54, 45), (45, 45, 45, 45), (54, 45, 54, 45)]
    local = {canonical(3, 2, 0, w): w for w in range(64) if w.bit_count() == 4}
    encoded = lambda a, b: a + (b << 9)
    assert [tuple(ranks[encoded(x, y)] for y in punctures) for x in punctures] == cap
    assert [tuple(local[selected[encoded(x, y)]] for y in punctures) for x in punctures] == answers
    for i, j in product(range(4), repeat=2):
        u = encoded(punctures[i], pairs[j])
        v = encoded(pairs[i], punctures[j])
        other = encoded(pairs[i], pairs[j])
        high = (2*(j%2) in (i, (i+1)%4))
        assert ranks[u] == 9-i%2 and ranks[v] == 8+high and ranks[other] == 8
        assert local[selected[u]] == (54, 46, 45, 53)[i]
        assert local[selected[other]] == (46, 46, 53, 53)[i]
        assert local[selected[v]] == ((54, 45)[j%2] if high else (46, 46, 53, 53)[i])
    print('Square residual maximum and four rows', cap[0][0], answers)


def verified_pair():
    need, menu, price = local_laws()
    reduced, words = residual(need, menu)
    names, ranks = [], bytearray()
    # Join in ordinary six-by-six row-major order. The lower left is full.
    a_rows = [sum(((g >> (3*j)) & 7) << (6*j) for j in range(3)) for g in range(512)]
    lower = sum(7 << (6*j) for j in range(3, 6))
    cross = positive = changed = 0
    for g in range(PAIR+1):
        a, b = g & F, g >> 9
        w = (27 if a & SQUARE == SQUARE else -27 if b & SQUARE == SQUARE
             else words[reduced[a], reduced[b]])
        label = canonical(3, 2, int(w < 0), abs(w)) if w else 0
        names.append(label)
        assert bool(label) == bool(menu[a] or menu[b])
        if label:
            assert is_clique(6, lower | a_rows[a] | (a_rows[b] << 21), label)
        level = int(bool(label))
        for e in edges(g):
            h = g ^ e
            cross += 1
            positive += bool(names[h])
            changed += bool(names[h]) and label != names[h]
            level = max(level, ranks[h] + (names[h] != label))
        assert price[a]+price[b] <= level <= (11 if a & SQUARE == SQUARE else
                                              10 if b & SQUARE == SQUARE else 9)
        ranks.append(level)
    assert (len(names), cross, positive) == (262144, 2359296, 1683504)
    assert ranks[F] == ranks[F << 9] == 6 and ranks[PAIR] == max(ranks) == 11
    stripe(names, ranks)
    print('Histogram', sorted(Counter(ranks).items()))
    print('Inputs, covers, positive covers, changes', len(names), cross, positive, changed)
    chain = list(worst_chain(PAIR, names, ranks))
    runs = [g for i, g in enumerate(chain) if names[g] and (not i or names[g] != names[chain[i-1]])]
    assert len(runs) == 11
    tags = ['A' if (names[g] & 7).bit_count()+((names[g] >> 6) & 7).bit_count() > 3
            else 'B' for g in runs]
    assert 'ABA' in ''.join(tags)
    print('One chain', [(hex(g), hex(names[g]), t) for g, t in zip(runs, tags, strict=True)])
    return names, ranks


if __name__ == '__main__':
    verified_pair()
