"""Two exact-five SAT inputs with the same raw supports and repaired labels but opposite complete scores."""

from collections import Counter
from fractions import Fraction as F

from projected_clause_labels_on_the_compact_sat_source import power_enclosure, tuple_price_enclosure
from check_tolerant_qhorn_thresholds_and_raw_witnesses import closest
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import tolerant_original_word


def two_sources(blocks, marked):
    if not (3 <= marked <= blocks//3):
        raise ValueError("reserve two disjoint host strips for the extra triples")
    def name(i, j):
        return 1+3*(i % blocks)+j
    a = [tuple((1 if i < marked else -1)*name(i, j) for j in range(3)) for i in range(blocks)]
    b = []
    for start, count in ((0, marked), (marked, blocks-marked)):
        for i in range(count):
            b.append(tuple(-name(start+(i+j) % count, j) for j in range(3)))
    stride = blocks//3
    c = [tuple(-name(i+j*stride, j) for j in range(3)) for i in range(blocks)]
    assert all(sum(abs(v) <= 3*marked for v in row) <= 1 for row in c)
    assert len({tuple(sorted(map(abs, row))) for row in a+b+c}) == 3*blocks
    for t in (1, 2):
        rows = a*t+b*(4-t)+c
        assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
        yield rows


def incidence_profiles():
    results = []
    for blocks, marked in ((12, 3), (24, 7), (60, 13)):
        first, second = two_sources(blocks, marked)
        assert set(first) == set(second)
        candidate, diagnostics = tolerant_original_word(set(first))
        assert len(diagnostics) == 1 and set(candidate.values()) == {0}
        assert diagnostics[0][2:] == (3*marked, 0)
        policies = []
        for t, rows in enumerate((first, second), 1):
            policy, distance, failed = closest(rows, candidate)
            policies.append(policy)
            assert distance == failed == t*marked
            ones = Counter()
            for row in rows:
                sites = tuple(sorted(map(abs, row)))
                for j, v in enumerate(sites):
                    ones[v] += policy[sites] >> j & 1
            assert Counter(min(x, 5-x) for x in ones.values()) == {0: 3*blocks-marked, t: marked}
            planted = {v: int(v <= 3*marked and (v-1) % 3 == 0) for v in candidate}
            assert all(any(planted[abs(l)] ^ (l < 0) for l in row) for row in rows)
        assert policies[0] == policies[1]
        results.append((3*blocks, len(first), 3*marked, len(policies[0])))
    return results


def native_prices():
    u = 10000
    n, j = 3*u, 48
    rho1 = power_enclosure(1-F(8*j, 25*n), u, 90)[0]
    assert rho1 > F(59, 10000)
    # (1-x/u)^u <= exp(-x) <= (1+x/u)^(-u), for every positive u.
    rho2_upper = power_enclosure(1/(1+F(192, 25*u)), u, 90)[1]
    assert rho2_upper < F(47, 100000)
    intervals = []
    for profile in ((n-j, j, 0), (n-j, 0, j)):
        lo, hi = tuple_price_enclosure(profile, u)
        intervals.append((float(lo), float(hi)))
    assert intervals[0][1]+32/2**25 < 3/32 < intervals[1][0]-32/2**25
    return float(rho1), float(rho2_upper), intervals


if __name__ == "__main__":
    print("Identical signed support, output chart and observed minority profiles", incidence_profiles())
    print("Full native prices for the same repaired labels at the two actual multiplicities", native_prices())
