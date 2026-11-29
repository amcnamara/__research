"""Independent exact separator spectra, native sign circuits, guide and physical costs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from coherent_sign_reads_for_a_hidden_witness import PrintedTagOracle
from completing_balanced_physical_witnesses import affine_chain
from eight_checked_tags_on_minimal_separators import (
    SixSignStar, eight_hit, forest_certificate, maximizing_list, projected_forests,
    shifted_projection, tree_shapes,
)
from four_classical_checks_after_sign_interrogation import (
    CoordinateFaceChecks, first_zero_budget, four_hit,
)
from native_witness_weights_on_the_common_template import registered_error
from one_hidden_witness_and_latin_source_operations import outlier_source, outlier_word
from passive_packet_perfect_sample import coin
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, partition_source
from sixteen_tag_stars_after_coherent_reads import floor_log2


def bareiss(matrix):
    """Fraction-free elimination with row pivoting. Give the ordinary determinant."""
    a = [list(row) for row in matrix]
    sign, divisor = 1, 1
    for j in range(len(a)-1):
        pivot_row = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot_row is None:
            return 0
        if pivot_row != j:
            a[j], a[pivot_row] = a[pivot_row], a[j]
            sign = -sign
        p = a[j][j]
        for i in range(j+1, len(a)):
            for k in range(j+1, len(a)):
                numerator = p*a[i][k]-a[i][j]*a[j][k]
                a[i][k], rem = divmod(numerator, divisor)
                assert rem == 0
        divisor = p
    return sign*a[-1][-1]


def independent_forests():
    trees = tree_shapes(8)
    assert [len(trees[n]) for n in range(1, 9)] == [1, 1, 1, 2, 3, 6, 11, 23]
    counts = forest_certificate()
    assert counts == {(5, 1): (8020, 6492, 0), (6, 1): (1278, 1276, 1),
                      (6, 2): (1278, 1276, 0), (7, 1): (23, 23, 0),
                      (7, 2): (23, 23, 0), (7, 3): (23, 23, 0)}
    minors = 0
    for d in (5, 6, 7):
        shapes = set(projected_forests(d, trees))
        for q in range(1, d-3):
            masks = [s for s in range(1 << d) if s.bit_count() <= q]
            entry = [sum(1-2*((mask & z).bit_count() % 2) for mask in masks)
                     for z in range(1 << d)]
            bound = 8*sum(comb(d-3, i) for i in range(q+1))
            for words in shapes:
                assert all(any(word ^ (1 << j) in words for word in words) for j in range(d))
                matrix = [[(bound if u == v else 0)-entry[u^v] for v in words] for u in words]
                assert matrix == shifted_projection(d, q, words)
                # Positive first seven leading determinants and nonnegative last
                # imply PSD by completing squares on the leading seven rows.
                for size in range(1, 8):
                    assert bareiss([row[:size] for row in matrix[:size]]) > 0
                determinant = bareiss(matrix)
                assert determinant >= 0 and (determinant == 0) == maximizing_list(d, q, words)
                if determinant == 0:
                    assert (d, q) == (6, 1) and tuple(63 ^ v for v in reversed(words)) == SixSignStar.offsets
                minors += 8
    return counts, minors


def equality_cases():
    rng = Random(144163)
    counts = Counter()
    for k in range(3, 12):
        cube = range(1 << k)
        if k <= 4:
            lists = combinations(cube, 8)
        else:
            lists = [rng.sample(cube, 8) for _ in range(90)]
            for _ in range(45):
                columns = rng.sample(range(k), k)
                cuts = sorted(rng.sample(range(1, k), 2))
                lengths = [cuts[0], cuts[1]-cuts[0], k-cuts[1]]
                for sizes in ((1, 1, 1), (1, 1, k-2), lengths):
                    offset = 0
                    free = []
                    for n in sizes:
                        free.append(sum(1 << j for j in columns[offset:offset+n]))
                        offset += n
                    base = rng.getrandbits(k)
                    lists.append([base ^ sum(mask for mask, b in zip(free, bits) if b)
                                  for bits in product(range(2), repeat=3)])
                # Keep a real affine dependence on four sites but break the full rectangle.
                face = [base ^ v for v in (0, 1, 2, 3)]
                lists.append(face+rng.sample([x for x in cube if x not in face], 4))
            if k >= 6:
                lists.append(SixSignStar.offsets)
        for words in lists:
            counts['distinct list tests including repeated trials'] += 1
            for b in range(1, k-1):
                matrix = shifted_projection(k, b, words)
                det = bareiss(matrix)
                assert det >= 0 and (det == 0) == maximizing_list(k, b, words)
                counts['all-budget determinants'] += 1
                counts['singular at cap'] += det == 0
    return dict(counts)


class ForcedDraws:
    def __init__(self, *values):
        self.values = iter(values)

    def randrange(self, upper):
        value = next(self.values)
        assert 0 <= value < upper
        return value


def literal_checks():
    n, base, common = affine_chain(1)
    code = AffineWitnesses(n, base)
    p = F(1, code.size+1)
    e = 3*p*p
    rng = Random(871857)
    totals = Counter()
    for k in range(3, 9):
        for secret in range(1 << k):
            _, rows = outlier_source(n, base, k, secret)
            masks = literal_masks(rows)
            special = outlier_word(n, k, secret)
            oracle = PrintedTagOracle(rows, len(base), n)

            def point_test(word):
                totals['literal row evaluations'] += len(rows)
                ok = loss(masks, word) == 0
                assert ok == (word == special)
                return ok

            def guide(r):
                return special if coin(e, r) else common(r)

            for b, folded in product((0, 1, 3), (False, True)):
                scheme = CoordinateFaceChecks(n, k, code.size+1, b, 3, folded=folded)
                assert scheme.coverage == eight_hit(k, b)
                h = scheme.coverage
                assert scheme.guide_price(e) == max(0, p-h)/e
                m = k-3
                suffix, prefix = divmod(secret, 1 << m)
                if folded and (suffix & 1):
                    prefix ^= (1 << m)-1
                before = oracle.calls
                amp = (scheme.circuit.amplitudes(scheme.query_oracle(oracle))
                       if scheme.circuit else [1])
                assert oracle.calls-before == min(m, b)
                den = sum(x*x for x in amp)
                assert F(amp[prefix]**2, den) == h
                if scheme.circuit:
                    phase = -1 if folded and suffix & 1 and scheme.circuit.reads % 2 else 1
                    assert all(x == phase*scheme.circuit.kernel((j^prefix).bit_count())
                               for j, x in enumerate(amp))
                totals['ordinary and pivot Walsh amplitudes'] += len(amp)
                miss = next((i for i, a in enumerate(amp) if a and i != prefix), None)
                for guess in [prefix]+([miss] if miss is not None else []):
                    rank = sum(x*x for x in amp[:guess])
                    for start in range(8):
                        forced = ForcedDraws(rank, start) if scheme.circuit else ForcedDraws(start)
                        prev = totals['literal row evaluations']
                        before = oracle.calls
                        word = scheme.inspect(oracle, point_test, forced)
                        checks = 1+(suffix-start) % 8 if guess == prefix else 8
                        assert word == (special if guess == prefix else None)
                        assert totals['literal row evaluations']-prev == checks*len(rows)
                        assert oracle.calls-before == min(m, b)
                        totals['forced face transcripts'] += 1
                before = oracle.calls
                word = scheme.draw(common, guide, oracle, point_test, rng)
                assert loss(masks, word) == 0 and oracle.calls-before <= b
                totals['corrected native witnesses'] += 1
            if k == 6:
                scheme = SixSignStar(n, code.size+1)
                amp = scheme.circuit.amplitudes(oracle)
                den = sum(x*x for x in amp)
                good = {secret ^ v for v in scheme.offsets}
                assert F(sum(amp[x]**2 for x in good), den) == scheme.coverage == F(1, 2)
                for guess, a in enumerate(amp):
                    assert a == 7-2*(secret^guess).bit_count()
                    rank = sum(x*x for x in amp[:guess])
                    for start in (0, 5):
                        before = oracle.calls
                        word = scheme.inspect(oracle, point_test, ForcedDraws(rank, start))
                        assert word == (special if guess in good else None) and oracle.calls == before+1
                        totals['exceptional star transcripts'] += 1
                assert not loss(masks, scheme.draw(common, guide, oracle, point_test, rng))
                totals['corrected native witnesses'] += 1
    return dict(totals)


def native_thresholds():
    rng = Random(102286)
    n, base, _ = affine_chain(11)
    sources = [(84, n, base)]
    for size in (12, 24, 48, 96, 192):
        n, base = partition_source(size, Random(size))
        sources.append((n, n, base))
    sources.append((676, n, base))
    table = []
    for k, n, base in sources:
        code = AffineWitnesses(n, base)
        p = F(1, code.size+1)
        b = next(i for i in range(k+1) if eight_hit(k, i) >= p)
        secret = rng.getrandbits(k)
        _, rows = outlier_source(n, base, k, secret)
        masks = literal_masks(rows)
        assert not loss(masks, code.uniform(rng)) and not loss(masks, outlier_word(n, k, secret))
        assert loss(masks, outlier_word(n, k, secret^1)) == 1
        table.append((k, len(code.basis), first_zero_budget(k, code.size+1, 1),
                      first_zero_budget(k, code.size+1, 4), b))
    assert table == [(84, 12, 26, 25, 25), (41, 8, 12, 11, 11), (83, 14, 24, 23, 23),
                     (167, 26, 48, 47, 47), (335, 50, 96, 95, 95), (671, 98, 191, 190, 190),
                     (676, 98, 193, 192, 191)]
    assert floor_log2((p-four_hit(676, 191))/(99*p*p)) == 89
    growth = []
    for t, d, lower in ((175, 134, 121), (233, 178, 164), (689, 523, 508)):
        k = 4*t-2
        n, base, _ = affine_chain(d-1)
        code = AffineWitnesses(n, base)
        assert len(code.basis) == d
        h4, h8 = four_hit(k, t), eight_hit(k, t)
        p = F(1, code.size+1)
        e = (d+1)*p*p
        assert h4 < p <= h8 and F(h8, h4) >= 2*(1-F(t, k-2))
        secret = rng.getrandbits(k)
        sites, rows = outlier_source(n, base, k, secret)
        masks = literal_masks(rows)
        assert (sites, len(rows)) == (n+6*k, 22*k+6*d-5)
        assert not loss(masks, code.uniform(rng)) and not loss(masks, outlier_word(n, k, secret))
        assert loss(masks, outlier_word(n, k, secret^1)) == 1
        padded = sites+2
        registers = padded+1+9*comb(padded, 3)
        _, eta = registered_error(48*comb(registers+2, 3), 1)
        assert eta < F(1, 1 << 16)
        assert floor_log2((p-h4)/e) == floor_log2(((1-F(1, 1 << 15))*p-h4)/e) == lower
        growth.append((k, t, d, len(rows), lower))
    return table, growth


if __name__ == "__main__":
    print("separator images and exact leading determinants", independent_forests(), flush=True)
    print("equality checks", equality_cases(), flush=True)
    print("printed query and guide runs", literal_checks(), flush=True)
    print("one/four/eight read thresholds and growing four-check guide log floors", native_thresholds())
