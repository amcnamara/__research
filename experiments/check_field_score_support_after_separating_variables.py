"""Exhaust projective activities from named truth tables, including cancellations."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod

from field_score_support_after_separating_variables import separator_support
from product_witness_field_queries import projective_point, witness_score
from weak_literal_advice import Field


def truth_vector(n, rows):
    return bytes(all(any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in row)
                     for row in rows) for x in range(1 << n))


def evaluations(field, data):
    """Apply the projective two-entry linear forms to the complete named tensor."""
    if len(data) == 1:
        return data
    zero = evaluations(field, data[::2])
    one = evaluations(field, data[1::2])
    out = bytearray()
    for j in range(field.q+1):
        a, b = projective_point(j, field)
        A, B = field.table[a], field.table[b]
        out.extend(A[x] ^ B[y] for x, y in zip(zero, one))
    return bytes(out)


def index(digits, K):
    key = 0
    for d in digits:
        key = K*key+d
    return key


def star_value(K, m, a):
    theta = F(K-1, K)
    overlap = 1-F(3,K)+F(3,K*K)
    return theta*(theta**(m+a) + theta**(2*m-a) - overlap**m)


def star_controls(field):
    K = field.q+1
    points = [projective_point(i, field) for i in range(K)]
    tested = direct = signings = 0
    for m in range(1, 5):
        n = 2*m+1
        # All possible counts of negative hub signs. Change literal slots and
        # private polarities in the second copy; the total support must agree.
        for a, flip in product(range(m+1), (False, True)):
            rows = []
            for i in range(m):
                hub = -1 if i < a else 1
                x, y = 2*i+2, 2*i+3
                rows.append((x if i % 2 else -x, -y, hub) if flip else (hub, x, y))
            truth = truth_vector(n, rows)
            full = evaluations(field, truth)
            support = F(len(full)-full.count(0), K**n)
            assert support == star_value(K, m, a)
            assert support == separator_support(n, rows, (1,), field)
            tested += len(full)
            signings += 1
            if m <= 2:
                words = [i for i, live in enumerate(truth) if live]
                for value, p in zip(full, product(points, repeat=n), strict=True):
                    assert value == witness_score(field, words, p)
                    direct += 1
    return signings, tested, direct


def component_factors(field, outside, selected, rows):
    """Restrict literal rows, preserving each named site even if it becomes free."""
    residual = []
    for row in rows:
        if any(selected.get(abs(l)) == (l > 0) for l in row):
            continue
        remaining = tuple(l for l in row if abs(l) not in selected)
        if not remaining:
            return None
        residual.append(remaining)
    factors = []
    todo = set(outside)
    while todo:
        group = {min(todo)}
        while True:
            adjacent = {abs(l) for row in residual if any(abs(v) in group for v in row)
                        for l in row}
            if adjacent <= group:
                break
            group |= adjacent
        todo -= group
        names = sorted(group)
        local = [tuple((1 if l > 0 else -1)*(names.index(abs(l))+1) for l in row)
                 for row in residual if abs(row[0]) in group]
        factors.append(([outside.index(v) for v in names],
                        evaluations(field, truth_vector(len(group), local))))
    return factors


def packing_controls(rows, n, K, surviving, nonzero):
    """Finner's inequality with half-integral weights, squared for exact comparisons."""
    free = n-len({abs(l) for row in rows for l in row})
    theta = F(K-1, K)
    survive = F(surviving, K**n)
    assert F(nonzero, K**n) <= theta**free*survive
    checks = fractional = 0
    for nums in product(range(3), repeat=len(rows)):
        if any(sum(d for d, row in zip(nums, rows) if v in map(abs, row)) > 2
               for v in range(1, n+1)):
            continue
        rhs = prod((1-F(1,K**len(row)))**d for d, row in zip(nums, rows))
        assert survive**2 <= rhs
        fractional += sum(nums) % 2
        checks += 1
    return checks, fractional


def separator_case(field, n, rows, cut):
    K = field.q+1
    theta = F(K-1, K)
    points = [projective_point(i, field) for i in range(K)]
    truth = truth_vector(n, rows)
    full = evaluations(field, truth)
    actual = len(full)-full.count(0)
    cut = tuple(cut)
    outside = [v for v in range(1, n+1) if v not in cut]
    factors = []
    union_sum = 0
    for bits in range(1 << len(cut)):
        selected = {c: (bits >> i) & 1 for i, c in enumerate(cut)}
        branch = component_factors(field, outside, selected, rows)
        factors.append(branch)
        if branch is not None:
            union_sum += prod(F(len(tab)-tab.count(0), len(tab)) for _, tab in branch)

    @cache
    def cut_table(values):
        return evaluations(field, bytes(values))

    survive = live = cancellation = 0
    for d in product(range(K), repeat=len(outside)):
        values = []
        for branch in factors:
            mass = int(branch is not None)
            for sites, tab in branch or ():
                mass = field.table[mass][tab[index((d[j] for j in sites), K)]]
            values.append(mass)
        live += any(values)
        combined = cut_table(tuple(values))
        if any(values):
            density = F(len(combined)-combined.count(0), len(combined))
            assert theta**len(cut) <= density <= (theta if cut else 1)
        for c, value in zip(product(range(K), repeat=len(cut)), combined, strict=True):
            addresses = dict(zip(outside, d)) | dict(zip(cut, c))
            p = [points[addresses[v]] for v in range(1, n+1)]
            assert value == full[index((addresses[v] for v in range(1, n+1)), K)]
            survive += all(any(p[abs(l)-1][int(l > 0)] for l in row) for row in rows)
            if not value and sum(bool(x) for x in values) >= 2 and all(all(points[i]) for i in c):
                cancellation += 1
    support = F(actual, K**n)
    assert support == separator_support(n, rows, cut, field)
    outside_live = F(live, K**len(outside))
    assert theta**len(cut)*outside_live <= support <= outside_live
    assert support <= theta**len(cut)*union_sum
    checks, fractional = packing_controls(rows, n, K, survive, actual)
    return len(full), checks, fractional, cancellation


def nonstar_controls(field):
    tests = (
        (7, ((1,2,4), (-2,3,-5), (1,-3,6)), (1,2)),
        (6, ((1,2), (-2,3), (1,-3), (-4,5)), (2,4)),
        (6, ((1,2,-3), (-1,2,3), (4,-5), (-4,5)), (3,4)),
        (5, ((1,2,3), (-1,-2,4), (1,-3,-5), (-2,4,5)), (1,2)),
        (4, ((1,), (-1,), (2,-3)), (2,)),
        (3, (), ()),
        (3, ((1,-2,3),), (1,2,3)),
    )
    counts = [separator_case(field, *args) for args in tests]
    assert counts[0][2] and counts[0][3]
    return tuple(map(sum, zip(*counts)))


def incidence_controls():
    """Verify the named degree bounds on stars and complete ternary scopes."""
    families = [[(1, 2*i+2, 2*i+3) for i in range(d)] for d in (1, 2, 8, 64)]
    families.extend(list(combinations(range(1, n+1), 3)) for n in (4, 5, 9, 17))
    for rows in families:
        names = sorted(set().union(*rows))
        degrees = {v: sum(v in row for row in rows) for v in names}
        delta = max(degrees.values())
        weights = [sum(F(1, degrees[v]) for v in row)/(1+2*delta) for row in rows]
        for v in names:
            assert sum(x for x, row in zip(weights, rows) if v in row) <= 1
        assert sum(weights) == F(len(names), 1+2*delta)
        if delta == len(rows):
            assert sum(weights) == 1
        if min(degrees.values()) == delta:
            assert F(len(rows), delta) == F(len(names), 3)
    field = Field(7)
    for cut in ((), (2,), (2, 1)):
        assert separator_support(2, ((1,-1), (2,2)), cut, field) == F(16,25)
        assert separator_support(2, ((),), cut, field) == 0
    assert separator_support(0, (), (), field) == 1
    m, a = 300, 129
    rows = [(1 if i < a else -1, 2*i+2, -2*i-3) for i in range(m)]
    assert separator_support(2*m+1, rows, (1,), field) == star_value(field.q+1, m, a)
    return len(families), 2*m+1


def scaling():
    for K in (3, 5, 9, 17):
        for m in range(1, 25):
            values = [star_value(K, m, a) for a in range(m+1)]
            assert values == values[::-1] and values[m//2] == min(values)
            assert values[0] == max(values)
    # m=q with a fixed fraction of signs reversed. The two limiting predictions
    # are exp(-1)+exp(-2)-exp(-3) and 2 exp(-3/2)-exp(-3).
    K, m = 1025, 1024
    endpoints = [star_value(K, m, a) for a in (0, m//2)]
    assert [10000*x//1 for x in endpoints] == [4532, 3963]
    return 96, [float(x) for x in endpoints]


if __name__ == "__main__":
    for modulus in (3, 7):
        field = Field(modulus)
        print("q, star signings, complete activities, direct named-word sums", field.q,
              *star_controls(field), flush=True)
        print("nonstar activities, fractional packing tests, half-odd weights, cancellations",
              *nonstar_controls(field), flush=True)
    print("balanced/extreme comparisons and q=m=1024 supports", scaling(), flush=True)
    print("degree profiles and named sites on the exact separator control", *incidence_controls())
