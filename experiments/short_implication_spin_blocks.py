"""Exact signs, cut weights, and certified threshold arithmetic for SB-CUT."""

from fractions import Fraction
from itertools import combinations, product

A = 341


def step(row, truth, shifted):
    return [A*sum(row) + row[(int(shifted)+truth*t) % 3] for t in range(3)]


def prior_row(controls, fields, shift, pos):
    row = [1, 1, 1]
    for j in range(pos + 1):
        if fields >> j & 1:
            row = [row[0], 2*row[1], 2*row[2]]
        if j < pos:
            row = step(row, controls[j], j == shift)
    return row


def truth_table(controls, fields, shift, i, j):
    ans = []
    for x, y in product(range(2), repeat=2):
        choices = list(controls)
        choices[i], choices[j] = x, y
        ans.append(sum(prior_row(choices, fields, shift, len(choices))))
    return ans


def test_signs():
    tested = [0, 0, 0]
    for edges in range(2, 6):
        for i, j in combinations(range(edges), 2):
            fixed = [e for e in range(edges) if e not in (i, j)]
            for values in product(range(2), repeat=len(fixed)):
                controls = [1]*edges
                for e, v in zip(fixed, values):
                    controls[e] = v
                for fields in range(1 << (edges + 1)):
                    for shift in range(-1, edges):
                        f = truth_table(controls, fields, shift, i, j)
                        det = f[0]*f[3] - f[1]*f[2]
                        row = prior_row(controls, fields, shift, i)
                        contrast = row[1] + row[2] - 2*row[0]
                        expected = 0 if 0 in controls[i+1:j] else contrast
                        if i <= shift <= j:
                            expected = -expected
                        assert (det > 0) - (det < 0) == (expected > 0) - (expected < 0)
                        tested[(det > 0) - (det < 0) + 1] += 1
    return tested


def dyadic_power_bounds(base, exponent, precision=128):
    scale = 1 << precision
    lo = base.numerator * scale // base.denominator
    hi = -(-base.numerator * scale // base.denominator)
    out_lo = out_hi = scale
    while exponent:
        if exponent & 1:
            out_lo = out_lo * lo // scale
            out_hi = -(-out_hi * hi // scale)
        exponent //= 2
        if exponent:
            lo = lo * lo // scale
            hi = -(-hi * hi // scale)
    return Fraction(out_lo, scale), Fraction(out_hi, scale)


def test_cut():
    table = truth_table([1, 1, 1], 5, -1, 0, 2)
    a, b, c, d = table
    assert [a,b,c,d] == [8940859392,8944353280,8944353960,8947849216]
    assert a*d-b*c == 21466447872
    beta = Fraction(a*d, b*c)
    # Bernoulli certifies beta**stride >= 2 without writing a billion-digit integer.
    stride = -(-(beta - 1).denominator // (beta - 1).numerator)
    assert 1 + stride * (beta-1) >= 2
    possible = list(combinations(range(4), 2))
    words = list(product(range(2), repeat=4))
    tested = thresholds = 0
    for mask in range(1, 1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if mask >> i & 1]
        cuts = []
        for x in words:
            size = sum(x[u] != x[v] for u, v in edges)
            w = 1
            for u, v in edges:
                w *= table[2*x[u]+1-x[v]] * table[2*(1-x[u])+x[v]]
            assert w == (a*d)**size * (b*c)**(len(edges)-size)
            cuts.append(size)
            tested += 1
        D = 2 * stride * 12  # beta**(D/2) >= 2**12
        for k in range(1, len(edges)+1):
            low, high = dyadic_power_bounds(beta, D//2*(2*k-1))
            low_log = (low.numerator // low.denominator).bit_length()-1
            high_log = (high.numerator // high.denominator).bit_length()-1
            assert low_log == high_log
            K = low_log
            totals = [dyadic_power_bounds(beta, D*s) for s in cuts]
            if max(cuts) >= k:
                assert sum(x for x, _ in totals) > 100*(1 << K)
            else:
                assert sum(y for _, y in totals)*100 < (1 << K)
            thresholds += 1
    return tested, thresholds


if __name__ == "__main__":
    negative, zero, positive = test_signs()
    words, thresholds = test_cut()
    print(f"{negative+zero+positive} ordered block signs ({negative} negative, {zero} zero, {positive} positive)")
    print(f"{words} exact paired cut weights; {thresholds} dyadically certified physical gap thresholds")
