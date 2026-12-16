"""Read a list of possible vectors of parallel SAT answers from a menu.

The table is chosen after seeing the public seed. No call reveals the
right count, the right vector or which trial is feasible to the decoder.
A literal 15-name check below uses two distinct extensions on the good
census, a flexible census and an empty one. Bit order starts at zero.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from types import SimpleNamespace

from testing_public_index_bits_in_signed_pruning import (
    HashBody, parse, public_rows, read_source, solutions, verify,
)
from weak_literal_advice import Field, interpolate, polynomial_roots


FIELD = Field(19)
Q = FIELD.q
RAW = tuple(range(Q))
H = Q*Q
CANON = (6, 10, 12)  # balanced 4-bit outputs starting with 0
FOLD = (0, 1, 2, 0)
PROB = (F(1, 2), F(1, 4), F(1, 4))


def digits(x, length=3):
    return tuple(x >> i & 1 for i in range(length))


def hash_bin(b, c, y):
    return FOLD[(FIELD.table[b][y] ^ c) & 3]


def rows(a, b, c):
    # The codeword evaluation is linear on the three Boolean answers.
    columns = [FIELD.table[b][FIELD.power(a, j)] for j in range(3)]
    return tuple((c >> i & 1) + sum((x >> i & 1) << j
                                    for j, x in enumerate(columns, 1)) for i in range(2))


def project(h, word):
    return FOLD[sum(((row & (2*word+1)).bit_count() & 1) << i
                    for i, row in enumerate(h))]


def source():
    cnf = set()

    def add(*r):
        assert len(set(map(abs, r))) == len(r)
        if len(r) < 3:
            z = next(x for x in range(1, 4) if x not in map(abs, r))
            add(*r, z)
            add(*r, -z)
        else:
            cnf.add(tuple(sorted(r, key=abs)))

    def gate(z, fn):
        for a, b in product(range(2), repeat=2):
            add(-6 if a else 6, -7 if b else 7, z if fn(a, b) else -z)

    # Variables 1..3 claim positive answers. The middle predicate
    # asks a bit and its opposite. The two others accept either bit.
    add(-2, 4)
    add(-2, -4)
    # Variable 5 is the high bit of the count. The low bit is public parity.
    for i, j in ((1, 2), (2, 3), (1, 3)):
        add(-i, -j, 5)
        add(i, j, -5)
    # Bits 6,7 are the two low bits of b*P(a)+c, via the public masks.
    # 13..15 are the last three positions of the balanced representative.
    gate(13, lambda a, b: a or not b)
    gate(14, lambda a, b: b or not a)
    gate(15, int.__xor__)
    # One-hot requests on 8..11, output 12.
    add(-8, -12)
    for j in (1, 2, 3):
        add(-(8+j), -12, 12+j)
        add(-(8+j), 12, -(12+j))
    return tuple(sorted(cnf))


def restrictions(k, h, j):
    return (14 | (k & 1), 32 | (k >> 1), h[0] | 64, h[1] | 128,
            *(1 << (8+i) | int(i == j) for i in range(4)))


@lru_cache(None)
def initial(cnf, j):
    return tuple(solutions(cnf, 15, [8+i if i == j else -8-i for i in range(4)]))


@lru_cache(None)
def filtered(cnf, equations):
    j, = [i for i, e in enumerate(equations[-4:]) if e & 1]
    return tuple(w for w in initial(cnf, j)
                 if all((e & (2*w+1)).bit_count() % 2 == 0 for e in equations))


def menu(cnf, k, h, flip):
    # A direct reader enumerates from the supplied clauses, then uses
    # one available support. The second table covers a decoy support.
    old = filtered(cnf, restrictions(k, h, 0))
    first = min((x & 7 for x in old), default=0)
    i = project(h, first)
    j = project(h, 3)
    if flip and all(row < 2 for row in h):
        return ((i+1) % 3, (i+2) % 3)
    if i == j:
        j = (j+1) % 3
    return tuple(sorted((i, j)))


def scores(a, emitted):
    # Evaluate only the publicly supplied answer table here.
    hit = [0]*Q
    baseline = 0
    norm = 0
    for b, c in product(RAW, repeat=2):
        vote = emitted(rows(a, b, c))
        assert len(vote) == len(set(vote)) == 2
        baseline += sum(PROB[i] for i in vote)
        norm += F(len(vote)*(3-len(vote)), 3)
        for y in RAW:
            hit[y] += int(hash_bin(b, c, y) in vote)
    gain = tuple((j-baseline)/H for j in hit)
    energy = sum(x*x for x in gain)
    assert energy <= (1-sum(x*x for x in PROB))*norm/H
    return gain, baseline/H, tuple(F(h, H) for h in hit)


def recover(gains, scale):
    # Weighted interpolation on signed excess, keeping only positive parts.
    # The finite scale determines the printed threshold.
    weights = [{y: int(scale*score) for y, score in enumerate(g) if scale*score >= 1}
               for g in gains]
    D, poly = interpolate(weights, 3, FIELD)

    def passes(v):
        return sum(row.get(FIELD.evaluate(v, a), 0) for a, row in enumerate(weights)) > D

    labels = set()
    for v in polynomial_roots(poly, 3, FIELD):
        if max(v) <= 1 and passes(v):
            labels.add(sum(x << i for i, x in enumerate(v)))
    # Cross-check the entire finite decoder including all false positives.
    assert labels == {x for x in range(8) if passes(digits(x))}
    return labels, D


def exact_columns():
    cnt = Counter()
    for y in RAW:
        for z in RAW:
            if y == z:
                continue
            tab = Counter((hash_bin(b, c, y), hash_bin(b, c, z))
                          for b, c in product(RAW, repeat=2))
            assert all(tab[i, j] == H*pi*pj for i, pi in enumerate(PROB)
                       for j, pj in enumerate(PROB))
            cnt['pair tables'] += 1
    for a, b, c in product(RAW, repeat=3):
        h = rows(a, b, c)
        for x in range(8):
            assert project(h, x) == hash_bin(b, c, FIELD.evaluate(digits(x), a))
            cnt['columns'] += 1
    print('exact affine image', dict(cnt))


def readlists():
    cnf = source()
    for flip in (False, True):
        candidates = set()
        for k in range(4):
            def replies(h):
                return menu(cnf, k, h, flip)
            data = [scores(a, replies) for a in RAW]
            gain = [row[0] for row in data]
            bas = sum(row[1] for row in data)/Q
            eligible = [x for x in range(8) if x.bit_count() == k]
            cover = {x: sum(data[a][2][FIELD.evaluate(digits(x), a)] for a in RAW)/Q
                     for x in eligible}
            scale = 6
            decoded, bound = recover(gain, scale)
            part = sorted(set(eligible) & decoded)
            candidates.update(part)
            print('perturb, count, scale, D', flip, k, scale, bound, 'baseline', bas,
                  'actual fractions', cover, 'kept', part)
            if k == 2:
                by_reader = Counter()
                for a, b, c in product(RAW, repeat=3):
                    table = replies(rows(a, b, c))
                    truth = hash_bin(b, c, FIELD.evaluate(digits(5), a))
                    by_reader[table.index(truth) if truth in table else None] += 1
                assert cover[5] == cover[3] == (F(117, 128) if flip else 1)
                assert cover[5] > bas and part == [3, 5]
                assert by_reader[None] == (352 if flip else 0)
                assert by_reader[0] > 0 and by_reader[1] > 0
                print('correct table slot over 4096 triples', dict(by_reader))
        print('census union', sorted(candidates))
        assert candidates == {0, 1, 3, 5}


def physical():
    cnf = source()
    cand = defaultdict(set)
    fixture = {}
    for h0, h1 in product(range(16), repeat=2):
        h = (h0, h1)
        for k in range(4):
            answers = defaultdict(list)
            for j in range(4):
                tab = filtered(cnf, restrictions(k, h, j))
                assert len(tab) == (2, 4, 2, 0)[k]
                for w in tab:
                    answers[w & 7].append(w >> 11 & 1)
            for word, bits in answers.items():
                assert len(bits) == 8 and all(bits[j] == bits[j+1] for j in range(0, 8, 2))
                predicted = CANON[project(h, word)]
                assert tuple(bits[::2]) == digits(predicted, 4)
            if k == 2:
                assert set(answers) == {5}
                assert project(h, 5) in menu(cnf, k, h, False)
            cand[k].add(tuple(sorted(answers)))
    print('all 256 row pairs across four counts', dict(cand))
    for a, b, c in product(RAW, repeat=3):
        h = rows(a, b, c)
        if project(h, 1) != project(h, 4):
            fixture.setdefault(project(h, 5), h)
    assert set(fixture) == {0, 1, 2}
    h = fixture[0]
    body = HashBody(15, cnf)
    blank = SimpleNamespace(**{k: getattr(body, k) for k in
                             ('mark', 'n', 'names', 'old', 'prefix', 'D',
                              'start', 'width_bits')}, source=())
    print('physical rows', h, len(cnf), body.n, len(body.base))
    stats = Counter()
    visits = []
    for sign, k, j in product((0, 1), (1, 2, 3), range(4)):
        r = restrictions(k, h, j)
        history = body.history(8, 4, list(r)+[0]*(body.q-9), 1 << 12, sign)
        arms = public_rows(body, None, history)
        _, eqs, pins, marker = parse(blank, arms)
        orig = tuple(sorted(read_source(blank, arms[1])))
        assert orig == cnf and eqs == r and marker == 1 << 12
        decoded = ((eqs[1] & 1) << 1) | (eqs[0] & 1)
        proj = eqs[2] ^ 64, eqs[3] ^ 128
        idx, = [d for d in range(4) if eqs[d+4] & 1]
        menu_bits = [pins[-1] ^ (CANON[t] >> idx & 1)
                     for t in menu(orig, decoded, proj, False)]
        outcomes = set()
        for w in filtered(orig, eqs):
            actual = (w & (marker >> 1)).bit_count() % 2 ^ pins[-1]
            outcomes.add(actual)
            for trial in (0, 1):
                passed = verify(body, pins, trial, arms[trial],
                                body.complete(pins, trial, [w]))
                stats['checked arms'] += 1
                assert passed == (trial == actual)
        if k == 2:
            assert len(outcomes) == 1 and outcomes.issubset(menu_bits)
            visits.append(pins)
        if not outcomes:
            assert k == 3
        stats[k, len(outcomes)] += 1
        del arms
    for s in (0, 4):
        for i, j in product(range(4), repeat=2):
            assert sum(x != y for x, y in zip(visits[s+i], visits[s+j])) == 2*int(i != j)
    assert stats[1, 2] > 0 and stats[3, 0] == stats[2, 1] == 8
    print('two requested signs', dict(stats))


if __name__ == '__main__':
    exact_columns()
    readlists()
    physical()
