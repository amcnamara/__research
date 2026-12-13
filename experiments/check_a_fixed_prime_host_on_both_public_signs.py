"""Exact finite anchor verification and the received public pair comparison."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
from sys import argv

from check_signed_joint_pins_on_five_parallel_planes import formula_with_offsets
from choosing_the_prime_lift_before_the_first_public_pair import solve as previous
from compressed_public_address_on_a_verified_sat_assignment import Field
from fixed_prime_rows_for_an_arbitrary_public_sat_input import (
    anchor, expand, grouped_word, host, proposal, quotient, satisfied, solve,
)
from local_prime_equations_for_a_first_public_prism_pair import independent
from recover_a_public_pair_from_five_parallel_planes import read as middle


def census():
    lines = list(anchor())
    assert len(lines) == 63
    assert len(independent(map(dict, lines), 13)) == 23
    masks = [[] for _ in range(24)]
    for line in lines:
        i, j, k = line
        a, b, c = line.values()
        masks[k].append((i, j, [
            [sum(1 << z for z in range(13) if (a*x+b*y+c*z+2) % 13 < 5)
             for y in range(13)] for x in range(13)]))
    values = [0]*24
    prefixes = [0]*24

    def visit(k):
        prefixes[k-1] += 1
        if k == 24:
            assert not any(values)
            return
        allowed = (1 << 13)-1
        for i, j, table in masks[k]:
            allowed &= table[values[i]][values[j]]
            if not allowed:
                return
        while allowed:
            bit = allowed & -allowed
            values[k] = bit.bit_length()-1
            visit(k+1)
            allowed ^= bit

    visit(1)
    assert prefixes == [1, 13, 169, 845, 10985, 54925, 105625, 78125, 1015625,
                        5078125, 9765625, 7223065, 2054197, 224471, 9375,
                        111, 1443, 7215, 13875, 10221, 2905, 327, 27, 1]
    print("anchor prefix counts", prefixes)


def structure(n):
    b = comb(n, 3)
    rows, h = host(n, ())
    degree = Counter(i for row in rows for i in row)
    assert set(degree) == set(range(47*b))
    assert Counter(degree.values()) == {5: 24*b, 13: 13*b, 14: 10*b}
    assert len(rows) == 143*b
    pairs = Counter(t for row in rows for t in combinations(sorted(row), 2))
    assert len(pairs) == 3*len(rows)
    assert len(independent(map(dict, rows), 13)) == 47*b
    print("source variables, groups, scopes, degrees", n, len(degree), len(rows),
          Counter(degree.values()))


def back_to_source(n, seed, word):
    """Independent replay of the printer's public naming tape, after a solve."""
    g = 47*comb(n, 3)
    rng = Random(seed)
    names = rng.sample(range(1, 23*g+4), 23*g+3)

    def take():
        return names.pop()*rng.choice((-1, 1))

    pad = [take() for _ in range(3)]
    assert all(word[abs(x)] == int(x < 0) for x in pad)
    offsets = [rng.randrange(13) for _ in range(g)]
    point = []
    for h in offsets:
        cells = [take() for _ in range(13)]
        j, = [i for i, x in enumerate(cells) if word[abs(x)] == int(x > 0)]
        point.append((j-h) % 13)
    decoded = {}
    for block, sites in enumerate(combinations(range(1, n+1), 3)):
        for j, site in enumerate(sites):
            decoded[site] = point[47*block+23+8*j]
    assert all(v in (0, 1) for v in decoded.values())
    assert tuple(point) == grouped_word(n, decoded)
    return decoded


def all_corners():
    rows, h = host(3, ())
    terms = [tuple(x*s for x, s in enumerate(sign, 1))
             for sign in product((-1, 1), repeat=3)]
    for k in range(256):
        active = [tuple(reversed(row)) for j, row in enumerate(terms) if (k >> j) & 1]
        m, y = host(3, active+active)
        assert m == rows and sum((v-u) % 13 for u, v in zip(h, y)) == k.bit_count()
        accepted = 0
        for bits in product((0, 1), repeat=3):
            word = dict(enumerate(bits, 1))
            point = grouped_word(3, word)
            ok = all(satisfied(r, point, u) for r, u in zip(m, y))
            assert ok == truth(active, word)
            accepted += ok
        assert accepted == 8-k.bit_count()
    print("all 256 center patterns, 2048 assignments")


def several_words():
    source = [(2, 3, 1), (-3, 1, 2), (1, -2, -3)]
    m, h = host(3, source)
    raw, _, _ = formula_with_offsets(m, 13, 44004, h)
    view = quotient(raw)
    assert view is not None and view[-2] == 3
    hits = set()
    for bits in product((0, 1), repeat=3):
        word = expand(raw, view, dict(enumerate(bits, 1)))
        if word:
            saved = back_to_source(3, 44004, word)
            assert truth(source, saved) and truth(raw, word)
            hits.add(tuple(saved[i] for i in (1, 2, 3)))
    assert len(hits) == 5 and solve(raw) is None
    print("distinct projected successes", len(hits), "corner pin declines")


def signed_source(n, blocked):
    # Seven corners per triple leave the same word on every overlap.
    fixed = {i: int(i % 3 == 1) for i in range(1, n+1)}
    rows = []
    for triple in combinations(range(1, n+1), 3):
        for signs in product((-1, 1), repeat=3):
            row = tuple(x*s for x, s in zip(triple, signs))
            if any(fixed[x] == int(s > 0) for x, s in zip(triple, signs)):
                rows.append(row)
            elif blocked and triple == (1, 2, 3):
                rows.append(row)
    return fixed, rows


def truth(clauses, word):
    return all(any(word[abs(x)] == int(x > 0) for x in row) for row in clauses)


def literal(n, verify):
    base = None
    for blocked in (False, True):
        fixed, source = signed_source(n, blocked)
        m, h = host(n, source)
        if not blocked:
            base = m, h
        else:
            assert m == base[0] and sum(x != y for x, y in zip(h, base[1])) == 1
        yes = 0
        for bits in product((0, 1), repeat=n):
            word = dict(enumerate(bits, 1))
            point = grouped_word(n, word)
            ok = all(satisfied(r, point, u) for r, u in zip(m, h))
            assert ok == truth(source, word) == (not blocked and word == fixed)
            yes += ok
        raw, planted, pairs = formula_with_offsets(m, 13, 1761, h)
        assert not truth(raw, planted)
        assert all(v == 8 for v in pairs.values())
        print("blocked, variables, clauses, pairs, source count", blocked,
              len(planted), len(raw), len(pairs), yes)
        if not blocked:
            saved = pairs
        else:
            assert saved == pairs
        assert len(raw) == 197519*comb(n, 3)+7
        if n == 3:
            literal_pairs = Counter(pair for row in raw for pair in combinations(sorted(row), 2))
            if blocked:
                assert literal_pairs == previous_pairs
            else:
                previous_pairs = literal_pairs
            assert middle(raw) is None and previous(raw) is None
        view = quotient(raw)
        assert view is not None
        chart, anchors, digits, signed, count, core = view
        assert count == n and len(core) == len(source)
        assert len(anchors) == 23*comb(n, 3)+1
        assert len(digits) == 24*comb(n, 3)
        print("quotient, equations", count, len(core), len(chart[-1]))
        successes = []
        for bits in product((0, 1), repeat=n):
            point = dict(enumerate(bits, 1))
            live = expand(raw, view, point)
            if live:
                successes.append(live)
        assert len(successes) == yes
        actual = solve(raw)
        assert (actual is None) == blocked
        if blocked:
            assert sum(not truth([r], first_word) for r in raw) == 1
        else:
            first_word = actual
            assert back_to_source(n, 1761, actual) == fixed
            assert actual == successes[0] and actual.keys() == planted.keys()
            assert truth(raw, actual)
            print("distance from prefix", sum(v != planted[x] for x, v in actual.items()))
        if verify:
            for bit in (0, 1):
                result = proposal(raw, bit)
                if blocked:
                    assert result is None
                else:
                    field = Field(result.Q)
                    point = [0, 1]*19+[2]
                    direction = [0]*39
                    direction[1] = 1
                    hit = result.dense(field, point, direction, 7)
                    assert hit
                    letter = hit & -hit
                    letter = min(letter, field.rotation(letter),
                                 field.rotation(field.rotation(letter)))
                    w, tie, stitch = result.address_rows(field, point, direction, 7, letter)
                    assert sum(w) == 2 and tie == stitch and any(tie)
                    print("labels, field, sign, symbol, responses", result.labels,
                          result.Q, bit, hit, w, tie, stitch)


if __name__ == "__main__":
    for n in (3, 4, 5, 9):
        structure(n)
    all_corners()
    several_words()
    literal(3, True)
    if "--larger" in argv:
        literal(4, False)
    if "--shorter" in argv:
        from check_interleaved_public_pivots_and_the_ternary_charge import shorter
        shorter()
    census()
