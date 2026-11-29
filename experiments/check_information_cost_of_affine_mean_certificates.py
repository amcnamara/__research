"""Check the entropy cost of independent bits and the distinct-scope SAT reduction."""

from fractions import Fraction as F
from itertools import product
from math import prod

from affine_average_loss_for_the_robust_row_mean import prescribed_affine_mean
from check_affine_average_loss_for_the_robust_row_mean import loss, parity_rows
from check_large_signed_classes_on_ordinary_gap_and_row_inputs import native_counts
from planar_old_scopes_for_the_robust_row_mean import grouped_tables
from reading_back_adaptive_clause_measurements import entropy_power


def independence_checks():
    scalar = products = projections = 0
    for denominator in range(1, 41):
        for count in range(denominator+1):
            p = F(count, denominator)
            # 2^(d H(p)) <= 2^(166 d p) (1+2^-166)^d, all integers after clearing.
            d = p.denominator
            assert entropy_power(p) <= 2**(166*p.numerator)*(1+F(1, 2**166))**d
            scalar += 1
    words = list(product((0, 1), repeat=3))
    for nums in product(range(9), repeat=3):
        marg = [F(i, 8) for i in nums]
        law = [prod(p if b else 1-p for b, p in zip(word, marg)) for word in words]
        for rhs in (0, 1):
            error = sum(w for word, w in zip(words, law) if sum(word) % 2 != rhs)
            assert error == (1-(-1)**rhs*prod(1-2*p for p in marg))/2
            assert error >= max(min(p, 1-p) for p in marg)
            products += 1
    for selected in range(1, 256):
        support = [word for i, word in enumerate(words) if selected >> i & 1]
        d = len(support)
        marg = [F(sum(word[i] for word in support), d) for i in range(3)]
        total_correlation_power = prod(entropy_power(p)**(d//p.denominator) for p in marg)/d**d
        for rhs in (0, 1):
            error_count = sum(sum(word) % 2 != rhs for word in support)
            error = F(error_count, d)
            independent = (1-(-1)**rhs*prod(1-2*p for p in marg))/2
            binary_divergence_power = F(1)
            if error_count:
                binary_divergence_power *= (error/independent)**error_count
            if error_count < d:
                binary_divergence_power *= ((1-error)/(1-independent))**(d-error_count)
            assert total_correlation_power >= binary_divergence_power >= 1
            projections += 1
    return scalar, products, projections


def margins():
    r = F(1, 256)
    for base, defects in ((0, F(1, 64)), (3, F(1, 10))):
        m = 5+16*defects+8*base+4*r
        rows = 79072+262400*defects+131200*base
        upper_rows = rows+159680*r
        affine = (F(252, 249)*(defects+r/8)+F(1, 498)+F(7*base, 1494)
                  +m/(1494*2**20)+upper_rows/2**126)
        product_lower = defects-r/8+F(3, 498)-F(1, 2**160)+F(23*base, 4980)
        assert rows/2**22-affine > F(1, 2**10)
        assert product_lower-upper_rows/2**22 > F(1, 2**12)
    yes_radius = (F(1, 498)+F(1, 1494*2**20))/8480+F(1, 2**126)
    assert yes_radius < F(1, 2**22) < F(1, 32*39920)


def split_scopes(source):
    fresh = max(abs(v) for row in source for v in row)+1
    guard, hub = fresh+len(source), fresh+len(source)+1
    rows = []
    for i, (a, b, c) in enumerate(source):
        y = fresh+i
        rows.extend(((a, b, y), (-y, c, a), (-guard, -hub, y)))
    return rows


def hardness_controls():
    scopes = [(1, 2, 3), (1, 3, 4)]
    corners = [tuple(a*s for a, s in zip((1, 2, 3), signs)) for signs in product((-1, 1), repeat=3)]
    sources = [[row] for row in corners]
    sources.extend([[a, tuple(s*x for s, x in zip(signs, scopes[1]))]
                    for a in corners for signs in product((-1, 1), repeat=3)])
    sources.extend([corners, [corners[0]]*8])
    assignments = 0
    examples = []
    for source in sources:
        rows = split_scopes(source)
        assert len(rows) == 3*len(source) == len({tuple(sorted(map(abs, row))) for row in rows})
        _, floor = grouped_tables(rows)
        assert floor == 0
        n = max(abs(v) for row in source for v in row)
        optimum = len(source)
        perfect = None
        for original in product((0, 1), repeat=n):
            word = dict(enumerate(original, 1))
            expected = loss(source, word)
            best = len(rows)
            for extra in product((0, 1), repeat=len(source)+2):
                image = word | dict(enumerate(extra, n+1))
                score = loss(rows, image)
                best = min(best, score)
                if not score:
                    perfect = image
                assignments += 1
            assert best == expected
            optimum = min(optimum, expected)
        if len(source) == 8:
            gates, count = native_counts(rows)
            if perfect is not None:
                pins = {abs(next(v for v in row if perfect[abs(v)] ^ (v < 0))) for row in rows}
                test = prescribed_affine_mean(rows, gates, count, [((v,), perfect[v]) for v in pins])
                assert test.expected_loss == 0 and test.radius < F(1, 2**22)
                examples.append((optimum, count, float(test.radius)))
            else:
                assert F(optimum, count) > F(1, 2**22)
                examples.append((optimum, count, float(F(optimum, count))))
    return assignments, examples


if __name__ == "__main__":
    margins()
    print("Entropy powers, independent parity bits, exact information projections:", independence_checks())
    print("Split-scope physical controls and original word comparisons:", hardness_controls())
