"""A single signed source per proposed census. No affine pins change.

The first experiment changes only old argument masks and the constant.
The second tests the parallel rank census and its answer to two new rows.
All integer vectors are over F2, least significant position first.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations
from types import SimpleNamespace

from scoring_public_census_lists_after_the_seed import (
    FIELD, Q, RAW, CANON, H, digits, recover,
)
from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import parity


def clauses(k):
    # The middle request would require both signs of 4. Bits 5 and 6
    # are zero. They distinguish the four masks even at a constant seed.
    s = {(1, -2, 4), (-1, -2, 4), (1, -2, -4), (-1, -2, -4)}
    for i in (5, 6):
        s.update((a, b, -i) for a, b in product((-1, 1), (-2, 2)))
    for w in range(8):
        if w.bit_count() != k:
            s.add(tuple(-j if (w >> (j-1)) & 1 else j for j in (1, 2, 3)))
    return tuple(sorted(s))


@lru_cache(maxsize=None)
def supports(source):
    return tuple(sorted(solutions(source, 6)))


def masks(a, b, c):
    cols = [FIELD.table[b][FIELD.power(a, j)] for j in range(3)]
    return tuple((i << 5) | ((c >> i) & 1)
                 | sum(((x >> i) & 1) << j for j, x in enumerate(cols, 1))
                 for i in range(4))


def ask(w, query):
    return sum(parity((2*w+1) & h) << j for j, h in enumerate(query))


def table(source, query, drop):
    # A menu reading every clause. Retain up to two candidate balanced
    # patterns, identifying complements. Pad in a fixed order. On selected
    # visible masks deliberately omit the first pattern.
    supp = supports(source)
    first = supp[0] & 7 if supp else 0
    hits = [ask(w, query) for w in (first, 3)]
    pairs = [y ^ (15*(y & 1)) for y in hits]
    order = list(dict.fromkeys(y for y in pairs+list(CANON) if y in CANON))
    if drop and not query[0] & 2 and pairs[0] in CANON:
        order.remove(pairs[0])
    return tuple(order[:2])


def code():
    for drop in (False, True):
        for k in range(4):
            source = clauses(k)
            cols = []
            found = 0
            for a in RAW:
                cnt = Counter()
                for b, c in product(RAW, repeat=2):
                    query = masks(a, b, c)
                    accepted = table(source, query, drop)
                    assert len(set(accepted)) == 2
                    for y in RAW:
                        t = FIELD.table[b][y] ^ c
                        cnt[y] += (t ^ (15*(t & 1))) in accepted
                    for w in range(8):
                        root = FIELD.evaluate(digits(w), a)
                        assert ask(w, query) == FIELD.table[b][root] ^ c
                # Each table accepts four of the 16 words. Center using this
                # absolute probability before conditioning on balance.
                gain = [F(cnt[y], H) - F(1, 4) for y in RAW]
                assert sum(t*t for t in gain) <= F(15, 16)*3
                cols.append(gain)
                found += cnt[FIELD.evaluate(digits(5), a)]
            decoded, bound = recover(cols, 16)
            kept = sorted(x for x in decoded if x.bit_count() == k)
            if k == 2:
                balanced = Q**3*6//16
                hit = F(found, balanced)
                assert hit == (F(1, 2) if drop else 1)
                assert (5 in kept) == (not drop)
                print('perturb, balanced, covered, bound, kept', drop,
                      balanced, found, bound, kept)


def basis(rows):
    """Canonical reduced rows. Missing pivots are not stored."""
    d = {}
    for x in rows:
        for j, v in d.items():
            if x >> j & 1:
                x ^= v
        if not x:
            continue
        j = x.bit_length()-1
        d = {i: v ^ (x if v >> j & 1 else 0) for i, v in d.items()}
        d[j] = x
    return tuple(d[j] for j in sorted(d, reverse=True))


def guess_rank():
    # Answer every NP bit by existential OR over independent subfamilies.
    # The projected bits are (1, x) for x in the 3-cube. Compare every
    # answer near the true rank and all 16 masks at the true rank.
    counts = Counter()
    universe = [2*w+1 for w in range(8)]
    for choices in range(256):
        W = [x for i, x in enumerate(universe) if choices >> i & 1]
        true = basis(W)
        for r in range(5):
            samples = [basis(T) for T in combinations(W, r) if len(basis(T)) == r]
            if not samples:
                assert r > len(true)
                continue
            proposed = tuple(sum(1 << i for i in range(4)
                                 if any(row[j] >> i & 1 for row in samples))
                             for j in range(r))
            if r != len(true):
                counts['smaller guesses changing the span'] += basis(proposed) != true
                continue
            assert proposed == true
            counts['true certificates'] += len(samples)
            for h in range(16):
                for b in (0, 1):
                    pred = any(parity(v & (h ^ (1-b))) for v in proposed)
                    assert pred == any(parity(x & h) == b for x in W)
                    counts['arm tests'] += 1
    # A vector assembled by existentially reading the coordinates need
    # not give even one admissible answer to a general parity mask.
    bad = (3, 5, 6)
    assert all(not parity(w) for w in bad) and parity(3 | 5 | 6)
    print('rank census', dict(counts))


@lru_cache(maxsize=None)
def factors(n, r):
    return tuple(a for a in range(1 << n) if a.bit_count() <= r)


def lift(w, tag, D, n, r):
    return sum(tag << (D*j) for j, a in enumerate(factors(n, r)) if w & a == a)


def apply(test, mask, D, n):
    # Multiply accepting affine factors, merging repeated variables.
    poly = {0}
    for row in test:
        nxt = set()
        for a in poly:
            for i in range(n+1):
                if (row ^ 1) >> i & 1:
                    nxt.symmetric_difference_update([a | ((1 << i) >> 1)])
        poly = nxt
    return sum(mask << (D*j) for j, a in enumerate(factors(n, len(test)))
               if a in poly)


def read(body, test, mask, sign, words):
    # Literal reparse and both complete arms for every surviving source word.
    data = body.history(len(test), 4, list(test)+[0]*(body.q-1-len(test)), mask, sign)
    arms = public_rows(body, None, data)
    bare = SimpleNamespace(**{k: getattr(body, k) for k in
                           ('mark', 'n', 'names', 'old', 'prefix', 'D',
                            'start', 'width_bits')}, source=())
    _, eqs, pins, h = parse(bare, arms)
    src = tuple(sorted(read_source(bare, arms[1])))
    assert src == tuple(sorted(body.source)) and h == mask and eqs == test
    assert pins == data
    bucket = set(w for w in solutions(src, body.names)
                 if all(not parity((2*w+1) & row) for row in eqs))
    assert bucket == set(words)
    for w, plain in words.items():
        for b in (0, 1):
            passed = verify(body, pins, b, arms[b], body.complete(pins, b, [w]))
            assert passed == (plain == (pins[-1] ^ b))
    return data, 2*len(bucket)


def literal():
    total = 0
    for k in range(4):
        body = HashBody(6, clauses(k))
        assert len(supports(body.source)) == (2, 4, 2, 0)[k]
        fixed = set()
        for a, b, c in ((1, 0, 6), (2, 1, 3), (8, 15, 5)):
            query = masks(a, b, c)
            assert len(set(query)) == 4
            for mask, sign in product(query, (0, 1)):
                words = {w: parity((2*w+1) & mask) for w in supports(body.source)}
                data, count = read(body, (), mask, sign, words)
                fixed.add(data[:body.start])
                total += count
        assert len(fixed) == 1
        print('k, lifted, active', k, body.n, len(body.base))
    print('zero-width signed arms', total)


def changing_rows():
    # Eight possible old names would increase the nonlinearity, but the
    # seven-name tag already has more old points than coordinates.
    body = HashBody(7, [(1, 2, 3)])
    universe = tuple(w for w in range(128) if body.verified(w))
    tags = {w: body.field.tag(w, body.t) for w in universe}
    spans = [basis(lift(w, tags[w], body.D, 7, r) for w in universe)
             for r in range(3)]
    assert len(spans[0]) < len(universe)
    counts = Counter()
    example = {}
    tests = tuple(product(range(16), repeat=2)) + ((243, 190), (8, 32), (64, 128))
    for test in tests:
        words = [w for w in universe if all(not parity((2*w+1) & a) for a in test)]
        for mask in (*range(16), 0x871dac82134f01, 1 << (body.D-1), 65569):
            plain = {w: parity(mask & tags[w]) for w in words}
            allowed = set(plain.values())
            ans = set()
            for b in (0, 1):
                linear = apply(test, mask ^ (1-b), body.D, 7)
                if any(parity(v & linear) for v in spans[2]):
                    ans.add(b)
            assert allowed == ans
            counts[len(ans)] += 1
            if mask >> 8 and len(words) <= 32:
                example.setdefault(len(ans), (test, mask, plain))
    arms = 0
    for test, mask, plain in example.values():
        for sign in (0, 1):
            arms += read(body, test, mask, sign, plain)[1]
    assert set(example) == {0, 1, 2}
    assert len(example[1][2]) == 28 and set(example[1][2].values()) == {1}
    print('rank by extra rows, measured answer sizes, signed arms',
          [len(s) for s in spans], dict(counts), arms)


if __name__ == '__main__':
    guess_rank()
    code()
    literal()
    changing_rows()
