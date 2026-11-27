"""Check one-edge signed thermodynamic integration and its cut-shell readout."""

from fractions import Fraction
from itertools import combinations
from math import comb, fsum, log


def sector_counts(n, edges):
    size = len(edges)
    words = [[0] * (size + 1) for _ in range(2)]
    hits = [[[0] * (size + 1) for _ in edges] for _ in range(2)]
    for x in range(1 << n):
        sector = (x ^ (x >> (n - 1))) & 1
        cut = [((x >> a) ^ (x >> b)) & 1 for a, b in edges]
        degree = sum(cut)
        words[sector][degree] += 1
        for e, b in enumerate(cut):
            hits[sector][e][degree] += b
    return words, hits


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def signed_bit_mean(words, hits, weights, keep):
    """Explicitly average the event that the reported sign is positive."""
    half = Fraction(1, 2)
    assert 0 <= keep <= 1
    prob_positive = 0
    for sector, edge_hits in enumerate(hits):
        z = dot(words[sector], weights)
        for counts in edge_hits:
            p_cut = Fraction(dot(counts, weights), z)
            p_report = p_cut if sector == 0 else 1 - p_cut
            prob_positive += half / len(edge_hits) * (keep*p_report + (1-keep)*half)
    return 2*prob_positive-1


def partition_mean(table, weights):
    total = dot(table, weights)
    first = sum(k * count * w for k, (count, w) in enumerate(zip(table, weights)))
    return first / total


def midpoint_checks(words, hits):
    m = len(words[0]) - 1
    panels = 100 * (m+1)**2
    for i in (0, panels//5, panels//2, panels-1):
        u = 1 + Fraction(2*i+1, 2*panels)
        weights = [u**k for k in range(m+1)]
        exact = signed_bit_mean(words, hits, weights, 1/u)
        derivatives = [dot(table[1:], [k * u**(k-1) for k in range(1, m+1)])
                       / dot(table, weights) for table in words]
        assert m*exact == derivatives[0]-derivatives[1]
    def integrand(i):
        u = 1 + (i+.5)/panels
        weights = [u**k for k in range(m+1)]
        return (partition_mean(words[0], weights)-partition_mean(words[1], weights))/u
    integral = fsum(integrand(i) for i in range(panels)) / panels
    endpoint = log(Fraction(dot(words[0], [2**k for k in range(m+1)]),
                            dot(words[1], [2**k for k in range(m+1)])))
    assert sum(words[0]) == sum(words[1])
    assert abs(integral-endpoint) < .01
    return endpoint


def shell_weights(K, j, m):
    # Ratios to binomial(K,j) keep the comparison efficient at the large K tested.
    weights = [Fraction(1)]
    for k in range(m):
        weights.append(weights[-1] * Fraction(j-k, K-j+k+1))
    return weights


def shell_checks(words, hits, K, endpoint):
    m = len(words[0])-1
    low, high = K//2, 2*K//3
    assert K % 6 == 0 and Fraction(low-m, K) >= Fraction(1, 4)
    def stats(j):
        weights = shell_weights(K, j, m)
        means = [partition_mean(table, weights) for table in words]
        odds = Fraction(dot(words[0], weights), dot(words[1], weights))
        return weights, means, odds
    _, lower_means, initial = stats(low)
    linear_terms, report_terms = [], []
    old_odds = initial
    report_count = 0
    for j in range(low, high):
        upper_weights, upper_means, new_odds = stats(j+1)
        h0, h1 = Fraction(K, K-j), Fraction(K, j+1)
        term = (h0*(lower_means[0]-lower_means[1])
                + h1*(upper_means[0]-upper_means[1]))/K
        linear_terms.append(float(term))
        assert abs(log(new_odds/old_odds)-float(term)) <= 36*(m/K)**2+1e-14
        # Directly enumerate both sides of the coin rule on every small shell
        # and at the endpoints/interior of each large reservoir.
        if K < 1000 or j in (low, (low+high)//2, high-1):
            lower_weights = shell_weights(K, j, m)
            if K < 1000:
                assert lower_weights == [Fraction(comb(K, j-k), comb(K, j)) for k in range(m+1)]
            lower_report = signed_bit_mean(words, hits, lower_weights, h0/3)
            upper_report = signed_bit_mean(words, hits, upper_weights, h1/3)
            contribution = m*(lower_report+upper_report)/(2*(high-low))
            assert contribution == term
            report_terms.append(float(contribution))
            report_count += 1
        old_odds, lower_means = new_odds, upper_means
    estimate = fsum(linear_terms)
    if K < 1000:
        assert fsum(report_terms) == estimate
    telescope = log(old_odds/initial)
    epsilon = 8*m*(m+1)/K
    assert abs(telescope-estimate) <= 6*m*m/K + 1e-13
    assert abs(log(initial)) <= epsilon + 1e-13
    assert abs(log(old_odds)-endpoint) <= epsilon + 1e-13
    assert abs(estimate-endpoint) <= 2*epsilon+6*m*m/K + 1e-13
    return report_count, high-low


if __name__ == '__main__':
    fixtures = [(2, [(0, 1)]), (3, [(0, 1), (1, 2)]), (4, [(0, 1), (1, 2)]),
                (3, list(combinations(range(3), 2))),
                (4, [(0, 1), (0, 2), (1, 3), (2, 3), (1, 2)]),
                (5, [(0, 1), (1, 2), (2, 4), (0, 3), (3, 4)])]
    report_count = shell_count = 0
    signs = set()
    for n, edges in fixtures:
        words, hits = sector_counts(n, edges)
        endpoint = midpoint_checks(words, hits)
        signs.add((endpoint > 0) - (endpoint < 0))
        m = len(edges)
        required = 800*m*(m+1)
        for K in (12*m, 6*((required+5)//6)):
            reports, shells = shell_checks(words, hits, K, endpoint)
            report_count += reports
            shell_count += shells
    assert signs == {-1, 0, 1}
    print(f'{len(fixtures)} canonical quadratures and 24 exact fugacity reports; '
          f'{report_count} exact lower/upper report pairs, {shell_count} shell increments, '
          '12 shell-to-canonical comparisons.')
