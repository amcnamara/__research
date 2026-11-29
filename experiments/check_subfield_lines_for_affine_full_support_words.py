"""Replay heterogeneous lists, actual field coordinates, sharp chart covers and both SAT prints."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from folded_literal_advice import field_product
from listing_live_walsh_modes_of_a_signed_pfaffian import ADD, MUL
from subfield_lines_for_affine_full_support_words import ExtensionField, cover_words, identity, prepare, prescribed_line_word
from zero_loss_moments_on_the_printed_five_row_source import lift_word


def fields():
    return [ExtensionField(p, mod) for p, mod in (
        (2, (1, 1, 1)), (2, (1, 1, 0, 1)), (3, (1, 0, 1)),
        (3, (1, 2, 0, 1)), (5, (2, 0, 1)), (7, (1, 0, 1)))]


def independent_mul(f, a, b):
    # Horner reduction against the monic modulus, with no shared convolution.
    acc = [0]*f.degree
    digits = f.digits(a)
    for coefficient in reversed(f.digits(b)):
        top = acc[-1]
        shifted = [0]+acc[:-1]
        acc = [(x+coefficient*y-top*z) % f.p for x, y, z in zip(shifted, digits, f.modulus)]
    return f.pack(acc)


def actual(f, matrix, word):
    return tuple(f.pack(sum(f.digits(independent_mul(f, a, b))[j] for a, b in zip(row, word))
                        for j in range(f.degree)) for row in matrix)


def arithmetic_checks():
    count = 0
    for f in fields():
        for a, b in product(range(f.order), repeat=2):
            assert independent_mul(f, a, b) == f.mul(a, b)
            if f.order == 9:
                assert f.mul(a, b) == MUL[a][b] and f.add(a, b) == ADD[a][b]
            if f.p == 2:
                mod = sum(c << i for i, c in enumerate(f.modulus))
                assert f.mul(a, b) == field_product(a, b, mod)
            if a:
                assert f.mul(a, f.inv(a)) == 1
            count += 1
    return count


def exhaustive_matrices():
    f = fields()[0]
    matrices = words = 0
    for entries in product(range(f.order), repeat=4):
        a, b, c, d = entries
        if f.mul(a, d) == f.mul(b, c):
            continue
        matrix = [[1, 0, a, b], [0, 1, c, d]]
        forbidden = [{(v+1) % f.order} for v in entries]
        chart = prepare(f, matrix, forbidden)
        assert chart is not None and chart.count == 1
        for rhs in product(range(f.order), repeat=2):
            word = chart.word(rhs)
            assert actual(f, matrix, word) == rhs and all(w not in s for w, s in zip(word, forbidden))
            assert chart.index_of(word) == 0
            words += 1
        matrices += 1
    return matrices, words


def heterogeneous(rng):
    stats = Counter()
    for f in fields():
        for run in range(18):
            r, m = 1+run % 3, 2*(1+run % 3)+1
            matrix = [identity(r)[i]+identity(r)[i]+[rng.randrange(f.order)] for i in range(r)]
            if run % 4:
                matrix = [[rng.randrange(f.order) for _ in range(m)] for _ in range(r)]
            if len(f.reduce(matrix, m)[1]) != r:
                continue
            limits = (1, f.p-1, f.order//f.p-1, f.p, f.order//f.p)
            blocked = [set(rng.sample(range(f.order), rng.choice(limits))) for _ in range(m)]
            pivots, free = [], []
            for cols in combinations(range(m), r):
                if len(f.reduce(([row[j] for j in cols] for row in matrix), r)[1]) == r:
                    if all(len(blocked[j]) < f.p for j in cols):
                        pivots.append(set(cols))
                    if all(len(blocked[j]) < f.order//f.p for j in cols):
                        free.append(set(cols))
            eligible = any(i.isdisjoint(j) for i in pivots for j in free)
            chart = prepare(f, matrix, blocked)
            assert (chart is not None) == eligible
            stats["basis_choices"] += 1
            if not eligible:
                stats["no_eligible_pair"] += 1
                continue
            rhs = tuple(rng.randrange(f.order) for _ in matrix)
            indices = range(chart.count) if chart.count <= 512 else [0, chart.count-1]+[
                rng.randrange(chart.count) for _ in range(14)]
            seen = {}
            for i in indices:
                word = chart.word(rhs, i)
                assert all(w not in s for w, s in zip(word, blocked)) and actual(f, matrix, word) == rhs
                assert chart.index_of(word) == i and seen.setdefault(word, i) == i
                stats["indexed_words"] += 1
            if chart.count <= 512:
                assert len(seen) == chart.count
                stats["whole_charts"] += 1
    return stats


def menus(rng):
    stats = Counter()
    for f in fields():
        if f.order > 27:
            continue
        for _ in range(8):
            matrix = [[1, 0, rng.randrange(f.order), 1, 0], [0, 1, rng.randrange(f.order), 0, 1]]
            blocked = [rng.randrange(f.order) for _ in range(5)]
            base = prepare(f, matrix, [{b} for b in blocked])
            rhs = (rng.randrange(f.order), rng.randrange(f.order))
            bank = []
            while len(bank) < min(f.p+1, 6):
                extra = [rng.randrange(f.order) for _ in range(3)]
                raw = [f.add(b, f.neg(f.dot(row[2:], extra))) for b, row in zip(rhs, matrix)]+extra
                if all(a != b for a, b in zip(raw, blocked)) and raw not in bank:
                    bank.append(raw)
            for k in range(1, f.p):
                for menu in combinations(bank, k):
                    chart = cover_words(base, blocked, menu)
                    for word in menu:
                        index = chart.index_of(word)
                        assert index is not None and chart.word(rhs, index) == tuple(word)
                        stats["reconstructed"] += 1
                    stats["menus"] += 1
    # All choices of nonzero input line and pivot functional, allowing either role assignment.
    for f in (fields()[0], fields()[2], fields()[4]):
        line = [(f.add(1, f.mul(f.p, z)), f.neg(f.add(1, f.mul(f.p, z)))) for z in range(f.p)]
        for swap, form, step in product((False, True), range(1, f.order), range(1, f.order)):
            if f.mul(form, step) % f.p == 0:
                continue
            contains = [f.mul(form, w[int(swap)]) % f.p != 0 and
                        f.mul(f.inv(step), w[1-int(swap)])//f.p != 0 for w in line]
            assert not all(contains)
            stats["ruled_out_charts"] += 1
    return stats


def prescribed(rng):
    count = arbitrary_pairs = 0
    for f in fields():
        for _ in range(16):
            r = 3
            matrix = [[rng.randrange(f.order) for _ in range(r)] for _ in range(r)]
            if len(f.reduce(matrix, r)[1]) < r:
                continue
            origins = [rng.randrange(f.order) for _ in range(r)]
            steps = [rng.randrange(1, f.order) for _ in range(r)]
            bans = [set(rng.sample(range(f.order), f.p-1)) for _ in range(r)]
            rhs = [rng.randrange(f.order) for _ in range(r)]
            y, x = prescribed_line_word(f, matrix, rhs, bans, origins, steps)
            assert all(f.add(a, b) == c and a not in blocked for a, b, c, blocked in zip(y, actual(f, matrix, x), rhs, bans))
            assert all(f.mul(f.inv(t), f.add(b, f.neg(a))) < f.p for b, a, t in zip(x, origins, steps))
            count += 1
    f = fields()[0]
    matrix = [[1, 2], [2, 2]]
    pairs = list(combinations(range(4), 2))
    for choices in product(pairs, repeat=2):
        origins = [a for a, _ in choices]
        steps = [a ^ b for a, b in choices]
        for rhs in product(range(4), repeat=2):
            y, x = prescribed_line_word(f, matrix, rhs, [{1}, {2}], origins, steps)
            assert y[0] != 1 and y[1] != 2 and all(b in pair for b, pair in zip(x, choices))
            assert tuple(a ^ b for a, b in zip(y, actual(f, matrix, x))) == rhs
            arbitrary_pairs += 1
    return count, arbitrary_pairs


def boundary(rng):
    f = fields()[2]
    matrix = [[1, 0, 1, 3], [0, 1, 1, 6]]
    tested = 0
    for b, c in product(range(9), repeat=2):
        chart = prepare(f, matrix, [{0}, {0}, {b}, {c}])
        for rhs in product(range(9), repeat=2):
            word = chart.word(rhs)
            assert actual(f, matrix, word) == rhs and all(x != y for x, y in zip(word, (0, 0, b, c)))
            tested += 1
    duplicate = prepare(f, matrix+[matrix[0]], [{0}]*4)
    assert duplicate.word([1, 2, 0]) is None and actual(f, matrix+[matrix[0]], duplicate.word([1, 2, 1])) == (1, 2, 1)
    assert prepare(f, [[], []], []).word((0, 0)) == ()
    assert prepare(f, [[1]], [{0}]) is None and prepare(f, [[]], []).word([1]) is None
    assert prepare(f, [[0]], [set(range(9))]) is None
    # Forty-bit order, with field arithmetic in the supplied polynomial basis.
    large = ExtensionField(1000003, (1, 0, 1))
    r = 7
    matrix = [identity(r)[i]+identity(r)[i]+[rng.randrange(large.order) for _ in range(5)] for i in range(r)]
    blocked = [{rng.randrange(large.order) for _ in range(3)} for _ in matrix[0]]
    chart = prepare(large, matrix, blocked)
    rhs = tuple(rng.randrange(large.order) for _ in matrix)
    for i in (0, chart.count-1, rng.randrange(chart.count)):
        word = chart.word(rhs, i)
        assert actual(large, matrix, word) == rhs and chart.index_of(word) == i
    # The ternary two-basis control has no nowhere-zero word at target zero.
    assert all(0 in ((x+y) % 3, (x-y) % 3) for x, y in product((1, 2), repeat=2))
    return tested, large.order.bit_length(), chart.count.bit_length()


def native(f, matrix, target, banned, word):
    values, clauses = [0, 0], []

    def group(a):
        head = len(values)+1
        ids = tuple(range(head, head+3))
        values.extend(int(i == a) for i in range(3))
        clauses.append(ids)
        for i, j in combinations(ids, 2):
            clauses.extend(((-i, -j, 1), (-i, -j, -1)))
        return ids

    def force(lit):
        clauses.extend((lit, a, 2*b) for a, b in product((-1, 1), repeat=2))

    digits = [[group(v) for v in f.digits(letter)] for letter in word]
    for sites, value in zip(digits, banned):
        a, b = f.digits(value)
        clauses.extend(((-sites[0][a], -sites[1][b], 1), (-sites[0][a], -sites[1][b], -1)))
    for row, rhs in zip(matrix, target):
        for h, end in enumerate(f.digits(rhs)):
            total = 0
            prev = group(total)
            force(prev[0])
            for j, entry in enumerate(row):
                for k, step in enumerate(f.powers):
                    coeff = f.digits(independent_mul(f, entry, step))[h]
                    if not coeff:
                        continue
                    total = (total+coeff*f.digits(word[j])[k]) % 3
                    cur = group(total)
                    clauses.extend((-prev[a], -digits[j][k][b], cur[(a+coeff*b) % 3])
                                   for a, b in product(range(3), repeat=2))
                    prev = cur
            force(prev[end])
    raw = sum(a << i for i, a in enumerate(values))
    assert all(any(values[abs(x)-1] ^ (x < 0) for x in row) for row in clauses)
    scanned = 0
    for decor, anchor in product((False, True), range(2)):
        _, n, blocks = print_native(clauses, decor)
        full = lift_word(clauses, raw, decor, anchor, False).to_bytes((n+7)//8, "little")
        def truth(lit):
            byte, bit = divmod(abs(lit)-1, 8)
            return ((full[byte] >> bit) & 1) ^ (lit < 0)
        assert all(any(map(truth, row)) for block in blocks for row in block)
        scanned += sum(map(len, blocks))
    return len(clauses), scanned


def projective_line(rng):
    f = fields()[2]
    rows = [[1]*9+[0], list(range(9))+[1]]
    banned = [rng.randrange(9) for _ in rows[0]]
    chart = prepare(f, rows, [{x} for x in banned])
    square = [[f.mul(a, b) for a, b in zip(rows[i], rows[j])] for i, j in ((0, 0), (0, 1), (1, 1))]
    Q = Fraction()
    for u in product(range(9), repeat=2):
        if not any(u):
            continue
        zeros = [j for j, col in enumerate(zip(*rows)) if f.dot(u, col) == 0]
        shortened = len(f.reduce(square, 10)[1])-len(f.reduce(([a[j] for j in zeros] for a in square), len(zeros))[1])
        assert len(zeros) == 1 and shortened == 2
        Q += Fraction(2*81*9**shortened, 8**(10-len(zeros)))
    assert Q == Fraction(2*81**2*80, 8**9) < 1
    raw = printed = 0
    for rhs in ((0, 0), (3, 7), (8, 4)):
        word = chart.word(rhs, rng.randrange(chart.count))
        assert actual(f, rows, word) == rhs
        a, b = native(f, rows, rhs, banned, word)
        raw += a
        printed += b
    return Q, raw, printed


if __name__ == "__main__":
    rng = Random(441879)
    print("Independent extension products:", arithmetic_checks())
    print("Invertible F4 matrices and all syndrome words:", exhaustive_matrices())
    print("Heterogeneous role eligibility and chart indices:", dict(heterogeneous(rng)))
    print("Simultaneous covered menus and sharp quadratic obstruction:", dict(menus(rng)))
    print("Prescribed orientations and exhaustive F4 pair-list targets:", prescribed(rng))
    print("Shifted F9 targets, large field bits, chart cardinality bits:", boundary(rng))
    print("Simple F9 fine coefficient, native source and printed rows:", projective_line(rng))
