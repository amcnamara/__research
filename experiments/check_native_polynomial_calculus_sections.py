"""Integer Boolean-ideal certificates for every row of both literal five-row printers."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from zero_loss_moments_on_the_printed_five_row_source import assemble_paths, literal_truth


ZERO = {}
ONE = {(0, 0, 0): 1}
RAW = [{tuple(int(i == j) for i in range(3)): 1} for j in range(3)]


def add(a, b, scale=1):
    result = Counter(a)
    for monomial, coefficient in b.items():
        result[monomial] += scale * coefficient
    return {m: c for m, c in result.items() if c}


def mul(a, b):
    result = Counter()
    for m, c in a.items():
        for n, d in b.items():
            result[tuple(i+j for i, j in zip(m, n))] += c*d
    return {m: c for m, c in result.items() if c}


def complement(a):
    return add(ONE, a, -1)


def truth(values, lit):
    val = values[abs(lit)-1]
    return val if lit > 0 else complement(val)


def failure(values, row):
    result = ONE
    for lit in row:
        result = mul(result, complement(truth(values, lit)))
    return result


def certificate(poly):
    """Exhibit poly - multilinear(poly) as a sum of Boolean-axiom multiples."""
    remainder = Counter()
    cofactors = [Counter() for _ in RAW]
    for powers, coefficient in poly.items():
        exponents = list(powers)
        for i in range(len(exponents)):
            while exponents[i] >= 2:
                exponents[i] -= 2
                cofactors[i][tuple(exponents)] += coefficient
                exponents[i] += 1
        remainder[tuple(exponents)] += coefficient
    reduced = {m: c for m, c in remainder.items() if c}
    recombined = reduced
    top = max((sum(m) for m in poly), default=0)
    for x, cofactor in zip(RAW, cofactors):
        term = mul(add(mul(x, x), x, -1), cofactor)
        assert all(sum(m) <= top for m in term)
        recombined = add(recombined, term)
    assert recombined == poly
    return reduced, sum(sum(c != 0 for c in q.values()) for q in cofactors)


def section(row, decorated, anchor):
    u, v, _ = (truth(RAW, lit) for lit in row)
    signals = [ZERO, u, add(add(u, v), mul(u, v), -1), ONE]
    if anchor:
        signals = [complement(s) for s in signals]
    values = [*RAW, signals[0]]
    for left, right in zip(signals, signals[1:]):
        values.extend((right, ONE, ONE))
        if decorated:
            values.append(complement(left))
    return [*values, ZERO]


def local_checks():
    stats = Counter()
    for ordering in permutations((1, 2, 3)):
        for signs in product((-1, 1), repeat=3):
            row = tuple(i*s for i, s in zip(ordering, signs))
            target = failure(RAW, row)
            for decorated, anchor in product((False, True), range(2)):
                _, n, blocks = print_native([row], decorated)
                masks = literal_masks(blocks[0])
                values = section(row, decorated, anchor)
                assert len(values) == n
                live = 0
                for printed in blocks[0]:
                    base = failure(values, printed)
                    reduced, count = certificate(base)
                    assert reduced in (ZERO, target)
                    assert all(sum(m) <= 6 for m in base)
                    live += bool(reduced)
                    stats["printed integer identities"] += 1
                    stats["Boolean-ideal cofactor monomials"] += count
                assert live == 1
                for val in values:
                    reduced, count = certificate(add(mul(val, val), val, -1))
                    assert not reduced
                    stats["native Boolean equations"] += 1
                    stats["Boolean-ideal cofactor monomials"] += count
                for source, switch in product(range(8), range(2)):
                    u, v, w = (literal_truth(source, lit) for lit in row)
                    full = assemble_paths([(0, u, switch, 1)], 3, source, decorated, anchor)
                    assert loss(masks, full) == (1-v)*(u ^ switch) + (1-w)*(1-switch)
                    stats["literal evaluations with private switch free"] += len(masks)
    return stats


def actual_shared_source():
    rows = ((1, -2, 3), (3, 4, -2), (-1, -4, 2), (-3, 2, 1), (4, 1, -3))
    stats = Counter()
    for decorated, anchor in product((False, True), range(2)):
        _, names, blocks = print_native(rows, decorated)
        masks = [literal_masks(block) for block in blocks]
        assert names == 5 + (13 if decorated else 10)*len(rows)
        for source, switches in product(range(16), range(1 << len(rows))):
            triples = [tuple(literal_truth(source, lit) for lit in row) for row in rows]
            paths = [(0, u, switches >> j & 1, 1) for j, (u, _, _) in enumerate(triples)]
            full = assemble_paths(paths, 4, source, decorated, anchor)
            for ms, (_, u, y, _), (_, v, w) in zip(masks, paths, triples):
                assert loss(ms, full) == (1-v)*(u ^ y)+(1-w)*(1-y)
                stats["shared native row evaluations"] += len(ms)
    return stats


def negative_controls():
    rows = [tuple(j+1 if not b else -j-1 for j, b in enumerate(word))
            for word in product(range(2), repeat=3)]
    sums = []
    for phase in range(2):
        polynomial = ZERO
        for row in rows:
            if sum(lit < 0 for lit in row) % 2 == phase:
                polynomial = add(polynomial, failure(RAW, row))
        sums.append({m: v % 2 for m, v in polynomial.items() if v % 2})
    assert sums[1] == {next(iter(x)): 1 for x in RAW}
    assert sums[0] == add(ONE, sums[1])
    assert {m: v % 2 for m, v in add(*sums).items() if v % 2} == ONE
    stats = Counter({"four-corner parity identities": len(sums)})
    for n in (2**24, 2**48, 2**96):
        d = n//64
        for p, r in product((2, 3, 5, 7), (1, 2, 3, 4)):
            assert d >= max(32*(p-1)**2*r, 24)
            rate = Fraction(d, 32*p*p*r)*Fraction(d, 16*n)**((p-1)*r)
            assert rate/n == Fraction(1, 2048*p*p*r)*Fraction(1, 1024)**((p-1)*r)
            stats["degree-size parameter comparisons"] += 1
    return stats


if __name__ == "__main__":
    print("Exact local section and Boolean ideal", local_checks())
    print("Complete shared-source switch words", actual_shared_source())
    print("Collapsed parity control and theorem parameters", negative_controls())
