"""Direct permanent sums, binary grids, near-minimal squares and polynomial exceptions."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from random import Random

from binary_free_lists_from_a_square_basis import (
    binary_word, certified_word, minor_sum, permanent_minor, pure_partners, square_weights, ternary_words,
)
from check_conditional_sat_words_from_local_bell_measurements import native_check, row_truths
from check_tensor_syndrome_words_with_full_schur_cube import native_ternary_word
from full_support_on_regular_column_directions import echelon, syndrome
from projective_character_isolation import integer_det
from tensor_syndrome_words_with_full_schur_cube import ternary_columns


def evaluate(columns, x, b, p):
    return tuple((rhs-sum(v[i]*a for a, v in zip(x, columns))) % p for i, rhs in enumerate(b))


def direct_minor(vectors):
    n = len(vectors)
    perm = sum(prod(vectors[j][i] for j, i in enumerate(order)) for order in permutations(range(n)))
    return integer_det([list(v) for v in vectors]), perm


def coefficient_checks():
    stats = Counter()
    fixtures = [(3, [(1, 0), (1, 1), (1, 2)]), (5, [(1, a) for a in (1, 2, 3)]),
                (5, [(1, 0), (0, 1), (1, 1), (1, 2), (1, 4)]),
                (3, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]),
                (7, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 2, 3), (4, 0, 1)])]
    for p, v in fixtures:
        r = len(v[0])
        h = square_weights(v, r, p)
        terms = {}
        for s in combinations(range(len(v)), r):
            dv, pv = direct_minor([v[j] for j in s])
            dh, _ = direct_minor([h[j] for j in s])
            terms[frozenset(s)] = dv*pv*dh % p
        assert sum(terms.values()) % p == 1
        for partition in product(range(3), repeat=len(v)):
            req = [j for j, a in enumerate(partition) if a == 1]
            erased = [j for j, a in enumerate(partition) if a == 2]
            if len(req) > r:
                continue
            expected = sum(c for s, c in terms.items() if set(req) <= s and s.isdisjoint(erased)) % p
            assert minor_sum(v, h, r, p, req, erased) == expected
            stats["bordered_sums"] += 1
        chosen = permanent_minor(v, r, p)
        assert terms[frozenset(chosen)] and len(chosen) == r
        for z in product(range(p), repeat=r):
            lhs = sum(direct_minor([v[j] for j in s])[0]*direct_minor([h[j] for j in s])[0]*
                      prod(sum(a*b for a, b in zip(v[j], z)) for j in s) for s in terms)
            assert (lhs-prod(z)) % p == 0
            stats["polynomial_points"] += 1
    return stats


def grid_checks(rng):
    stats = Counter()
    for p, v in ((3, [(1, 0), (1, 1), (1, 2)]), (5, [(1, 1), (1, 2), (1, 3)])):
        bins = list(combinations(range(p), 2))
        for choices in product(bins, repeat=len(v)):
            bs = list(product(range(p), repeat=2)) if p == 3 else [tuple(rng.randrange(p) for _ in range(2))]
            for b in bs:
                banned = tuple(rng.randrange(p) for _ in range(2))
                y, x = binary_word(v, b, banned, choices, p)
                assert y == evaluate(v, x, b, p) and all(a != b for a, b in zip(y, banned))
                assert all(a in pair for a, pair in zip(x, choices))
                good = [a for a in product(*choices) if all(u != w for u, w in zip(evaluate(v, a, b, p), banned))]
                assert x in good and len(good) >= 2**(len(v)-2)
                stats["list_targets"] += 1
                stats["literal_words"] += 2**len(v)
    return stats


def veronese(v, r, p):
    return tuple(v[i]*v[j] % p for i, j in combinations_with_replacement(range(r), 2))


def rank(rows, width, p):
    return len(echelon(rows, width, p)[1])


def quotient_checks():
    stats = Counter()
    for r, p in ((2, 3), (2, 5), (3, 3)):
        axes = [tuple(int(j == i) for j in range(r)) for i in range(r)]
        directions = [(0,)*i + (1,) + rest for i in range(r) for rest in product(range(p), repeat=r-i-1)]
        width = r*(r+1)//2
        squares = [veronese(v, r, p) for v in directions]
        diagonal = [veronese(v, r, p) for v in axes]
        for mask in range(1 << len(directions)):
            active = [j for j in range(len(directions)) if mask >> j & 1]
            rows = [squares[j] for j in active]
            s2 = rank(rows, width, p)
            if s2 < r or rank(rows+diagonal, width, p) != s2:
                continue
            cols = [directions[j] for j in active]
            a = len(pure_partners(cols, r)[1])
            assert a <= 2*(s2-r)
            if p == 3:
                assert 2*a <= 3*(s2-r)
            stats["certifying_direction_sets"] += 1
            stats["general_equality_positive"] += int(a > 0 and a == 2*(s2-r))
    # Direct sums realize the general bound on unbounded ranks over F5 with a flexible final pair.
    for k in range(1, 9):
        v = [(0,)*(2*i)+(1, c)+(0,)*(2*k-2*i-2) for i in range(k) for c in (1, 2, 3)]
        assert len(pure_partners(v, 2*k)[1]) == 2*k
        assert rank([veronese(x, 2*k, 5) for x in v], k*(2*k+1), 5) == 3*k
        stats["sharp_direct_sums"] += 1
    assert stats["general_equality_positive"]
    return stats


def large_block_words(rng):
    results = []
    for blocks, tails in ((7, 3), (24, 4)):
        p, r = 5, 2*blocks+tails
        columns = []
        for i in range(blocks):
            for c in (1, 2, 3):
                columns.append((0,)*(2*i)+(1, c)+(0,)*(r-2*i-2))
        singles = [tuple(int(i == j) for i in range(r)) for j in range(2*blocks, r)]
        columns.extend(singles)
        columns.extend(tuple((a+b) % p for a, b in zip(left, right)) for left, right in zip(singles, singles[1:]))
        for i in range(blocks):
            columns.append(tuple((a+b) % p for a, b in zip(columns[3*i], singles[i % tails])))
        pairs = [tuple(rng.sample(range(p), 2)) for _ in columns]
        rhs = [rng.randrange(p) for _ in range(r)]
        bans = [rng.randrange(p) for _ in range(r)]
        y, x = binary_word(columns, rhs, bans, pairs, p)
        assert y == evaluate(columns, x, rhs, p) and all(a != b for a, b in zip(y, bans))
        assert all(a in pair for a, pair in zip(x, pairs))
        results.append((r, len(columns), len(pure_partners(columns, r)[1])))
    # A growing projection flag still repairs all earlier pivots after the final choice.
    r, p = 31, 3
    triangular = [tuple(int(i <= j) for i in range(r)) for j in range(r)]
    rhs = [rng.randrange(p) for _ in range(r)]
    y, x = binary_word(triangular, rhs, [0]*r, [(1, 2)]*r, p)
    assert all(y) and all(x) and evaluate(triangular, x, rhs, p) == y
    return results, r


def threshold_checks(rng):
    stats = Counter()
    for r in range(1, 6):
        eye = [tuple(int(i == j) for i in range(r)) for j in range(r)]
        for extra in range(5):
            for v in (eye+[(0,)*r]*extra, eye+[tuple(rng.randrange(3) for _ in range(r)) for _ in range(extra)]):
                vb = [rng.randrange(3) for _ in v]
                pb = [rng.randrange(3) for _ in range(r)]
                for b in ((0,)*r, tuple(rng.randrange(3) for _ in range(r))):
                    actual = set(ternary_words(v, b, pb, vb))
                    options = [tuple(a for a in range(3) if a != beta) for beta in vb]
                    expected = set()
                    for x in product(*options):
                        y = evaluate(v, x, b, 3)
                        if all(a != beta for a, beta in zip(y, pb)):
                            expected.add(y+x)
                    assert actual == expected and len(actual) >= 2**extra
                    stats["enumerated_words"] += len(actual)
                    for cap in (0, 1, 2, 3, 8, 16):
                        if 2**extra > cap:
                            assert len(actual) >= cap+1
                            stats["large_fiber_certificates"] += 1
                        else:
                            assert 2**extra <= cap and len(v)-len(eye) == extra
                            stats["bounded_residuals"] += 1
            sharp = set(ternary_words(eye+[(0,)*r]*extra, (1,)*r, [0]*r, [0]*(r+extra)))
            assert len(sharp) == 2**extra
            stats["sharp_lower_counts"] += 1
    for omega, r, t in product(range(3, 33), range(1, 13), range(9)):
        assert omega**(2*r+t) * 2**(6*r) <= omega**(6*(r+t))
        stats["larger_field_costs"] += 1
    return stats


def original_seed(rng):
    cols = ternary_columns()
    rng.shuffle(cols)
    # Invertible row transvections and independent column scalings obscure the seed presentation.
    changed = [list(v) for v in cols]
    for j in range(18):
        a, b = rng.sample(range(6), 2)
        c = rng.choice((1, 2))
        for v in changed:
            v[a] = (v[a]+c*v[b]) % 3
    changed = [tuple(c*x % 3 for x in v) for v, c in zip(changed, rng.choices((1, 2), k=len(changed)))]
    banned = [rng.randrange(3) for _ in changed]
    target = tuple(rng.randrange(3) for _ in range(6))
    word = certified_word(changed, target, banned, 3)
    assert word is not None and syndrome(changed, word, 6, 3) == target
    assert all(a != b for a, b in zip(word, banned))
    return native_ternary_word(changed, target, banned, word)


def exception_verifier():
    signed = [tuple((-1 if b else 1)*(i+1) for i, b in enumerate(bits)) for bits in product((0, 1), repeat=3)]
    yes, no = signed[1:], signed
    trials = printed = 0
    for t, cap in product(range(5), (0, 1, 2, 4, 8, 16)):
        v = [(1, 0), (0, 1)]+[(0, 0)]*t
        words = tuple(ternary_words(v, (1, 1), [0, 0], [0]*len(v)))
        assert len(words) == 2**t
        selected = words[:min(cap+1, len(words))]
        for formula in (yes, no):
            failed = 0
            for w in selected:
                label = sum((a == 2) << i for i, a in enumerate(w[4:]))
                decoded = (int(label < min(cap, len(words)-1)), 0, 0)
                lost = row_truths(formula, decoded).count(False)
                failed += 32*lost >= 3*len(formula)
                printed += native_check(formula, decoded)
            assert (failed == len(selected)) == (formula == no)
            trials += 1
    return trials, printed


if __name__ == "__main__":
    rng = Random(450727)
    print("Direct bordered sums and diagonal polynomial evaluations:", dict(coefficient_checks()))
    print("Arbitrary binary lists and full physical choices:", dict(grid_checks(rng)))
    print("Square-certified direction sets and sharp families:", dict(quotient_checks()))
    print("Recovered words on connected support before repair and triangular flag:", large_block_words(rng))
    print("Exact fibers, polynomial exception cases and cardinalities:", dict(threshold_checks(rng)))
    print("Shuffled 56-column source clauses and native rows:", original_seed(rng))
    print("Old SAT decisions with exceptions and complete native row scores:", exception_verifier())
