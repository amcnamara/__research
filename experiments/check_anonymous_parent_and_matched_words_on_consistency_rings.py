"""Recover hidden SAT parents, count complete fibers and score words from the received rings."""

from collections import Counter
from itertools import product
from random import Random

from check_odd_right_labels_on_the_zero_noise_folded_sat_test import contradictory_source
from check_original_sat_bits_in_repeated_bank_signatures import native_samples
from check_signed_ring_loss_on_two_scope_sat_reductions import loss, scopes
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from independent_separating_parities_for_two_scope_sat import read_scopes
from reading_variable_consistency_rings_from_signed_sat_clauses import (
    forced_head_word, minority_pin, nested_head_word, read_ring,
)


def torus_groups(side):
    def v(i, j, k):
        return 1+3*((i % side)*side+j % side)+k
    groups = [tuple(v(i, j, k) for k in range(3)) for i, j in product(range(side), repeat=2)]
    exterior = [(v(i, j, 0), v(i+1, j, 1), v(i, j+1, 2)) for i, j in product(range(side), repeat=2)]
    return groups, exterior


def correct_heads(groups, exterior, chosen):
    """Set one head true in each exterior having three false heads."""
    heads = {s[k]: b for s, (k, b) in zip(groups, chosen, strict=True)}
    changed = []
    for scope in exterior:
        if all(heads.get(v, 1) == 0 for v in scope):
            heads[scope[0]] = 1
            changed.append(scope[0])
    return heads, changed


def guarded_parent(groups, exterior, heads):
    rows = []
    word = {v: heads.get(v, 1) for s in groups for v in s}
    for scope in groups:
        k, = (i for i, v in enumerate(scope) if v in heads)
        rows.extend(literal_row(scope, h) for h in range(8) if h >> k & 1 != word[scope[k]])
    rows.extend(tuple(v if word[v] else -v for v in s) for s in exterior)
    assert not loss(rows, word)
    return rows, word


def disguise(rows, seed):
    rng = Random(seed)
    names = sorted({abs(v) for row in rows for v in row})
    shuffled = list(names)
    rng.shuffle(shuffled)
    rename = {v: s*rng.choice((-1, 1)) for v, s in zip(names, shuffled)}
    result = []
    for row in rows:
        renamed = [rename[abs(v)]*(1 if v > 0 else -1) for v in row]
        rng.shuffle(renamed)
        result.append(tuple(renamed))
    rng.shuffle(result)
    return result, rename


def check_schedule(rows, word, schedule):
    totals, holes, _ = read_scopes(Counter(rows))
    assert not loss(rows, word)
    for s, value in totals.items():
        v, = schedule.intersection(s)
        if value == 3:
            assert word[v] == minority_pin(holes[s], s.index(v))
    return len(schedule), len(totals)


def source_spelling(rows):
    result, rename = disguise(encode(rows).rows, 16321)
    away = {abs(after): before for before, after in rename.items()}
    recovered = read_ring(Counter(result))
    parent = {}
    for row in recovered.clauses:
        for a in row:
            q, tag = divmod(away[a.z]-1, 4)
            assert tag == 2 and (away[a.x], away[a.y], away[a.t]) == (4*q+1, 4*q+2, 4*q+4)
            v = rows[q//3][q % 3]
            assert parent.setdefault(abs(a.literal), abs(v)) == abs(v)
            assert (v > 0) == (a.literal > 0)
    expected = Counter(tuple(sorted(row, key=abs)) for row in rows)
    remapped = Counter(tuple(sorted((parent[abs(v)]*(1 if v > 0 else -1) for v in r), key=abs)) for r in recovered.old)
    assert remapped == expected
    return result, rename, recovered


def full_fibers():
    old = [(1, 2, 3), (-1, -2, 3)]
    printed = encode(old).rows
    # Truth-table columns packed in bytes, one bit for each of all 2^24 received words.
    nbytes = 1 << 21
    columns = {}
    for k in range(24):
        if k < 3:
            pattern = bytes([sum(((i >> k) & 1) << i for i in range(8))])
        else:
            half = 1 << (k-3)
            pattern = bytes(half) + bytes([255])*half
        columns[k+1] = int.from_bytes(pattern*(nbytes//len(pattern)), "little")
    passing = (1 << (8*nbytes))-1
    for row in printed:
        a, b, c = (columns[abs(v)] if v > 0 else ~columns[-v] for v in row)
        passing &= a | b | c
    sizes = []
    for t in product(range(2), repeat=3):
        active = passing
        for v, b in zip((1, 5, 9), t):
            active &= columns[v] if b else ~columns[v]
        expected = 25
        for row in old:
            k = sum(t[abs(v)-1] ^ (v < 0) for v in row)
            expected *= (1 << k)-1-int(k == 3)
        assert expected == active.bit_count()
        sizes.append(expected)
    assert sum(sizes) == passing.bit_count()
    hidden, _ = disguise(printed, 9332)
    # Both possible role pairings on the isolated original scope recover a valid parent.
    parent = read_ring(Counter(hidden))
    for t in product(range(2), repeat=3):
        w = dict(enumerate(t, 1))
        if not loss(parent.old, w):
            full, _ = parent.extend(w)
            assert not loss(hidden, full)
    return 1 << 24, sizes


def anonymous_words(side):
    rng = Random(38119+side)
    groups, outside = torus_groups(side)
    heads, _ = correct_heads(groups, outside, [(rng.randrange(3), rng.randrange(2)) for _ in groups])
    rows, _ = guarded_parent(groups, outside, heads)
    hidden, rename, parent = source_spelling(rows)
    base = forced_head_word(parent.old)
    full, matching = parent.extend(base, matched=True)
    sizes = check_schedule(hidden, full, matching)
    n = len(full)
    restored = {i*n+v-1: full[abs(w)] ^ (w < 0) for v, w in rename.items() for i in range(2)}
    physical = native_samples(scopes(encode(rows).rows), restored, n, 16, 896)
    return len(rows), len(hidden), sizes, physical


def nested():
    groups, exterior = torus_groups(2)
    heads, _ = correct_heads(groups, exterior, [(k % 3, k % 2) for k in range(len(groups))])
    rows, _ = guarded_parent(groups, exterior, heads)
    stats = []
    for depth in (1, 2, 3):
        # The next ring can take a separately renamed AND signed spell of the preceding print.
        rows, _ = disguise(encode(rows).rows, 23186+depth)
        result, layers = nested_head_word(Counter(rows))
        assert layers == depth and not loss(rows, result)
        stats.append((layers, len(rows), len(result)))
    return stats


if __name__ == "__main__":
    print("Complete 24-site fiber table and isolated ambiguous roles", full_fibers())
    old = contradictory_source()
    print("Named degrees on the hidden NO ring", len(source_spelling(old)[-1].old))
    print("Anonymous sign-aware matchings, full words and 896-factor named verifiers",
          [anonymous_words(side) for side in (2, 5)])
    print("Three hidden depths with fresh intermediate names and gauges", nested())
