"""Bounded-degree naming, projected proof rules, all gate rows and both size bounds."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, multiply, native_images, raw_names, row_failure, value,
)


PRIMES = (2, 3, 5, 7)


def all_gate_rows():
    stats = Counter()
    for p in PRIMES:
        for table in range(256):
            gates = [((0, 1), 6), ((1, 2), 8), ((0,), 1), ((3, 4, 5), table)]
            images, excess = compose(raw_names(3), gates, p)
            assert excess is None
            for j, (parents, t) in enumerate(gates, 3):
                for row in defining_rows(parents, t, j):
                    assert not row_failure(images, row, p)
                    stats["projected defining clauses"] += 1
                assert multiply(images[j], images[j], p) == images[j]
                stats["projected Boolean axioms"] += 1
            for word in range(8):
                truth = evaluate_gates([word >> j & 1 for j in range(3)], gates)
                assert truth == [value(poly, word, p) for poly in images]
                stats["named truth values"] += len(truth)
    return stats


def formal_add(f, g, p, coefficient=1):
    return add(f, g, p, coefficient)


def formal_product(f, g, p):
    result = Counter()
    for a, x in f.items():
        for b, y in g.items():
            result[tuple(sorted((*a, *b)))] += x*y
    return {m: x % p for m, x in result.items() if x % p}


def formal_image(f, images, p):
    result = {}
    for term, coefficient in f.items():
        mapped = {(): coefficient}
        for i in term:
            mapped = formal_product(mapped, images[i], p)
        result = formal_add(result, mapped, p)
    return result


def formal_value(f, word, p):
    return sum(c for m, c in f.items() if all(word >> i & 1 for i in m)) % p


def projected_steps():
    stats = Counter()
    rng = Random(231)
    for p in PRIMES:
        gates = [((0, 1), 8), ((1, 2), 14), ((3, 4), 6), ((5, 3), 14)]
        images, _ = compose(raw_names(3), gates, p)
        names = [{tuple(i for i in range(3) if mask >> i & 1): c for mask, c in poly.items()}
                 for poly in images]
        cap = max(len(m) for poly in names for m in poly)
        for poly in names[3:]:
            excluded = formal_product(poly, formal_add(poly, {(): 1}, p, -1), p)
            assert excluded and all(formal_value(excluded, x, p) == 0 for x in range(8))
            stats["nonzero formal projected tautologies"] += 1
        for _ in range(64):
            def sample():
                result = {}
                for _ in range(6):
                    term = tuple(sorted(rng.randrange(len(names)) for _ in range(rng.randrange(3))))
                    result = formal_add(result, {term: rng.randrange(1, p)}, p)
                return result
            f, g, guard = sample(), sample(), sample()
            c = rng.randrange(1, p)
            sf, sg, sh = [formal_image(v, names, p) for v in (f, g, guard)]
            combined, multiplied = formal_add(f, g, p, c), formal_product(f, g, p)
            assert formal_image(combined, names, p) == formal_add(sf, sg, p, c)
            assert formal_image(multiplied, names, p) == formal_product(sf, sg, p)
            for poly in (combined, multiplied):
                image = formal_image(poly, names, p)
                assert max(map(len, image), default=0) <= cap*max(map(len, poly), default=0)
            for word in range(8):
                a, b, side = (formal_value(v, word, p) for v in (sf, sg, sh))
                if (side == 0 or a == 0) and b == 0:
                    assert side == 0 or formal_value(formal_add(sf, sg, p, c), word, p) == 0
                if side == 0 or a == 0:
                    assert side == 0 or formal_value(formal_product(sf, sg, p), word, p) == 0
                stats["projected sound rule assignments"] += 1
            stats["formal substitution identities"] += 2
    return stats


def gate_controls():
    stats = Counter()
    n = 7
    for p in PRIMES:
        parity = []
        previous = 0
        for j in range(1, n):
            parity.append(((previous, j), 6))
            previous = n+len(parity)-1
        images, _ = compose(raw_names(n), parity, p)
        actual = max(m.bit_count() for m in images[-1])
        assert actual == (1 if p == 2 else n)
        # One early gate is reused twice per layer, through large syntactic depth.
        doubling = [((0, 1), 8)]
        for j in range(1, 38):
            doubling.append(((n+j-1, n+j-1), 8))
        images, excess = compose(raw_names(n), doubling, p, 2)
        assert excess is None and images[n:] == [{3: 1}]*len(doubling)
        stats["deep reused gate names of degree two"] += len(doubling)
        growing = [(parents, 8) for parents, _ in parity]
        growing.append(((previous, previous), 6))
        images, excess = compose(raw_names(n), growing, p, 3)
        assert excess == (n+2, 15, 1)
        full, _ = compose(raw_names(n), growing, p)
        assert full[-1] == {} and max(m.bit_count() for m in full[-2]) == n
        stats["internal high-degree controls"] += 1
    return stats


def native_section_controls():
    stats = Counter()
    rows = [(1, -2, 3), (-2, 3, -1), (3, 1, -2)]*4
    for p, decorated, anchor in product(PRIMES, (False, True), range(2)):
        first, n, blocks = print_native(rows, decorated)
        initial = native_images(rows, decorated, anchor, p)
        assert n == len(initial) and first == 4
        helpers = []
        for source, block in zip(rows, blocks):
            expected = row_failure(raw_names(3), source, p)
            values = [row_failure(initial, clause, p) for clause in block]
            assert values.count(expected) == 1 and all(v == {} or v == expected for v in values)
            # Read the actual right helper from the printed guard adjacent to the first pair.
            helpers.append(block[2][2]-1)
            stats["native clause-polynomial images"] += len(block)
        gates = []
        previous = helpers[0]
        for right in helpers[1:]:
            gates.append(((previous, right), 8))
            previous = n+len(gates)-1
        gates.append(((previous, 0), 8))
        gates.append(((previous, n+len(gates)-1), 6))
        on_full, _ = compose(raw_names(n), gates, p)
        on_section, _ = compose(initial, gates, p, 2)
        assert max(m.bit_count() for m in on_full[previous]) == len(rows)
        assert on_section[previous] == {0: 1}
        assert on_section[-1] == add({0: 1}, raw_names(1)[0], p, -1)
        for j, (parents, t) in enumerate(gates, n):
            for row in defining_rows(parents, t, j):
                assert not row_failure(on_section, row, p)
                stats["gate clauses on true native section"] += 1
        stats["high native degree with low section degree"] += 1
    return stats


def log_lower(n, d, p, r):
    return Fraction(d, 32*p*p*r)*Fraction(d, 16*n)**((p-1)*r)


def parameter_controls():
    stats = Counter()
    for shift in (430, 640, 1024):
        n, degree = 1 << shift, 1 << (shift-192)
        for p, k, r, power in product((2, 3, 5), (1, 2, 3), (1, 2), (1, 2, 3)):
            m = n**power
            diluted = log_lower(n+m, degree//k, p, r)
            projected = log_lower(n, degree, p, r*k)
            assert projected == Fraction(degree, 32*p*p*r*k*2**(196*(p-1)*r*k))
            assert diluted > 0 and min(degree//k, degree) >= 32*(p-1)**2*r*k
            stats["augmented and projected bounds"] += 1
            if (shift, p, k, r, power) == (1024, 2, 2, 1, 2):
                assert projected == 2**432 and diluted < Fraction(1, 2**390)
    return stats


if __name__ == "__main__":
    print("Truth-table gate axioms over four primes", all_gate_rows())
    print("Ordinary polynomial proof substitution", projected_steps())
    print("Unbounded reuse and internal degree controls", gate_controls())
    print("Nonlinear names on both full native sections", native_section_controls())
    print("The two size lower bounds", parameter_controls())
