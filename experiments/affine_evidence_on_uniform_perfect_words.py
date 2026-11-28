"""Exhaust the data, physical leaves and affine selector charts on a small graph."""

from collections import Counter
from fractions import Fraction
from random import Random


def parity(x):
    return x.bit_count() % 2


def evaluate(rows, value):
    return sum(parity(row & value) << i for i, row in enumerate(rows))


def span(generators):
    out = {0}
    for g in generators:
        out.update({v ^ g for v in out})
    return out


def one_system(n, edges, rows):
    size = len(edges)
    degree = max(sum(i in edge for edge in edges) for i in range(n))
    counts = Counter()
    possible = [set() for _ in range(1 << len(rows))]
    charts = [set() for _ in range(1 << len(rows))]
    walsh = Counter()
    for x in range(1 << n):
        cut = sum((1 & ((x >> i) ^ (x >> j))) << e for e, (i, j) in enumerate(edges))
        base = sum((1 ^ ((x >> i) & 1)) << e for e, (i, _) in enumerate(edges))
        data_base = evaluate(rows, x | (base << n))
        col = [evaluate(rows, 1 << (n + e)) for e in range(size)]
        group = span(col[e] for e in range(size) if cut >> e & 1)
        direct = Counter()
        for z in range(1 << size):
            if (z ^ base) & ~cut:
                continue
            b = evaluate(rows, x | (z << n))
            direct[b] += 1
            counts[b] += 1
            possible[b].add(x)
        for b in range(1 << len(rows)):
            affine = (b ^ data_base) in group
            assert direct[b] == ((1 << cut.bit_count()) // len(group) if affine else 0)
            failed_flat = any(
                parity(y & (b ^ data_base)) and
                all(not parity(y & col[e]) for e in range(size) if cut >> e & 1)
                for y in range(1 << len(rows)))
            assert failed_flat != affine
        for t in range(1 << size):
            b = evaluate(rows, x | ((base ^ (t & cut)) << n))
            charts[b].add((t, x))
            for y in range(1 << len(rows)):
                walsh[y] += 1 - 2 * parity(y & b)
    full = sum(counts.values())
    k = len(rows)
    for b, compatible in enumerate(possible):
        total_selectors = sum((1 - 2 * parity(y & b)) * walsh[y] for y in walsh) // (1 << k)
        assert total_selectors == len(charts[b])
        word = compatible_word(n, edges, rows, b)
        assert (word is None) == (not compatible)
        if word is not None:
            data, leaves, selectors = word
            assert (selectors, data) in charts[b]
            assert evaluate(rows, data | (leaves << n)) == b
        if not compatible:
            continue
        t = min(charts[b])[0]
        data = {x for selector, x in charts[b] if selector == t}
        point = min(data)
        assert span(x ^ point for x in data) == {x ^ point for x in data}
        assert len(data) * (1 << k) >= 1 << n and data <= compatible
        assert Fraction(counts[b], full) >= Fraction(1, 2 * (1 + (1 << degree))) ** k
    return sum(map(bool, possible))


def sum_quadratic_signs(active, terms):
    """Sum a Boolean quadratic phase, using monomial masks and XOR coefficients."""
    factor = 1
    while True:
        cross = next((m for m in terms if m.bit_count() == 2), None)
        if cross is None:
            if terms - {0}:
                return 0
            return (-factor if 0 in terms else factor) << active.bit_count()
        i = cross & -cross
        j = cross ^ i
        remainder = {m for m in terms if not (m & cross)}
        left = [m ^ i for m in terms if m != cross and m & i]
        right = [m ^ j for m in terms if m != cross and m & j]
        for a in left:
            for b in right:
                remainder.symmetric_difference_update([a | b])
        active ^= cross
        factor *= 2
        terms = remainder


def selector_equations(n, edges, rows, answers):
    result = []
    for row_num, row in enumerate(rows):
        terms = {1 << i for i in range(n) if row >> i & 1}
        if answers >> row_num & 1:
            terms.add(0)
        for e, (u, v) in enumerate(edges):
            selector = 1 << (n + e)
            if row & selector:
                terms.symmetric_difference_update([0, 1 << u, selector | (1 << u),
                                                   selector | (1 << v)])
        result.append(terms)
    return result


def solution_count(active, equations):
    combined = [set()]
    for equation in equations:
        combined += [old ^ equation for old in combined]
    return sum(sum_quadratic_signs(active, phase) for phase in combined) // len(combined)


def restrict_site(equations, bit, value):
    result = []
    for equation in equations:
        terms = {m for m in equation if not (m & bit)}
        if value:
            terms.symmetric_difference_update(m ^ bit for m in equation if m & bit)
        result.append(terms)
    return result


def compatible_word(n, edges, rows, answers):
    """Return data, leaves and their selector chart, or None for impossible answers."""
    equations = selector_equations(n, edges, rows, answers)
    active = (1 << (n + len(edges))) - 1
    if not solution_count(active, equations):
        return None
    bits = 0
    while active:
        bit = active & -active
        active ^= bit
        zero = restrict_site(equations, bit, False)
        if solution_count(active, zero):
            equations = zero
        else:
            equations = restrict_site(equations, bit, True)
            bits |= bit
    selectors = bits >> n
    data = bits & ((1 << n) - 1)
    leaves = sum((1 ^ (1 & (data >> (v if selectors >> e & 1 else u)))) << e
                 for e, (u, v) in enumerate(edges))
    return data, leaves, selectors


if __name__ == "__main__":
    rng = Random(53119)
    edges = [(0, 1), (1, 2), (2, 0), (2, 3)]
    evidence = sum(one_system(4, edges, [rng.randrange(256) for _ in range(k)])
                   for k in range(1, 5) for _ in range(12))
    checks = 0
    for n in range(1, 7):
        masks = [0] + [1 << i for i in range(n)]
        masks += [(1 << i) | (1 << j) for i in range(n) for j in range(i)]
        for _ in range(12):
            terms = [m for m in masks if rng.randrange(2)]
            def value(x):
                return sum((m & x) == m for m in terms) % 2
            assert sum_quadratic_signs((1 << n) - 1, set(terms)) == sum(1 - 2 * value(x) for x in range(1 << n))
            checks += 1
    n = 72
    cycle = [(i, (i + 1) % n) for i in range(n)]
    rows = [rng.getrandbits(2 * n) for _ in range(3)]
    for answers in range(8):
        data, leaves, _ = compatible_word(n, cycle, rows, answers)
        assert evaluate(rows, data | (leaves << n)) == answers
        assert all(len({(data >> i) & 1, (data >> j) & 1, (leaves >> e) & 1}) == 2
                   for e, (i, j) in enumerate(cycle))
    print("Constructed all eight prescribed answers on a 144-bit full register")
    print(f"{evidence} nonempty global evidence outcomes on 48 systems; "
          f"{checks} exact quadratic elimination controls")
