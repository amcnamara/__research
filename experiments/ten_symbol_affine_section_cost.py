"""Exact signed sections of the ten-symbol clause-to-variable verifier."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod


TRIPLES = tuple(product((0, 1), repeat=3))
SYMBOLS = (
    (1, 0, 0), (1, 0, 0), (0, 1, 0), (0, 1, 0), (0, 0, 1), (0, 0, 1),
    (1, 1, 1), (0, 1, 1), (1, 0, 1), (1, 1, 0),
)


def project(vector, modulus=None):
    result = (sum(vector), *(sum(v * row[i] for v, row in zip(vector, SYMBOLS))
                              for i in range(3)))
    return result if modulus is None else tuple(a % modulus for a in result)


def lift(marginals, free=(0,) * 6):
    """Solve using 111, 011, 101, 110 as the remaining four columns."""
    mass, *ports = project((*free, 0, 0, 0, 0))
    residual = tuple(a - b for a, b in zip(marginals, ports))
    unit = 1 - mass
    return (*free, sum(residual) - 2 * unit, *(unit - z for z in residual))


def false_probability(marginals):
    return prod(1 if x == 0 else 0 if x == 1 else Fraction(1, 2) for x in marginals)


def check_sparse_vectors(modulus):
    best = {}
    sparse_count = 0
    for size in range(1, 5):
        for sites in combinations(range(10), size):
            for first in product(range(1, modulus), repeat=size - 1):
                last = (1 - sum(first)) % modulus
                if not last:
                    continue
                values = (*first, last)
                marginals = tuple(sum(c * SYMBOLS[j][i] for j, c in zip(sites, values)) % modulus
                                  for i in range(3))
                best.setdefault(marginals, size)
                if size <= 2:
                    sparse_count += 1
                    failure = false_probability(marginals)
                    assert failure <= Fraction(size - 1, 2)
                    assert failure <= (Fraction(1, 4) if size == 2 else 0)
    assert len(best) == modulus**3
    for truth in TRIPLES:
        vector = [0] * 10
        if any(truth):
            vector[SYMBOLS.index(truth)] = 1
        else:
            vector[0] = vector[2] = 1
            vector[9] = -1
        assert project(vector) == (1, *truth)
        assert project(vector, modulus) == (1, *truth)
        assert best[truth] == sum(v % modulus != 0 for v in vector) == (1 if any(truth) else 3)
    return best, sparse_count


def ports(assignment, clause, modulus):
    return tuple(assignment[abs(lit) - 1] if lit > 0 else (1 - assignment[-lit - 1]) % modulus
                 for lit in clause)


def section_vs_boolean(clauses, n, modulus, best, source_pins=None, clause_pins=None):
    source_pins = source_pins or {}
    clause_pins = clause_pins or {}
    min_section = min_boolean_loss = None
    all_minimizers_boolean = True
    used = {abs(lit) - 1 for clause in clauses for lit in clause}
    for assignment in product(range(modulus), repeat=n):
        if any(assignment[i] != value for i, value in source_pins.items()):
            continue
        literals = [ports(assignment, clause, modulus) for clause in clauses]
        if any(literals[i] != SYMBOLS[symbol] for i, symbol in clause_pins.items()):
            continue
        sizes = [best[row] for row in literals]
        cost = sum(sizes)
        boolean = all(assignment[i] in (0, 1) for i in used)
        if boolean:
            loss = sum(not any(row) for row in literals)
            min_boolean_loss = loss if min_boolean_loss is None else min(loss, min_boolean_loss)
        if min_section is None or cost < min_section:
            min_section = cost
            all_minimizers_boolean = boolean
        elif cost == min_section:
            all_minimizers_boolean &= boolean
    assert (min_boolean_loss is None) == (min_section is None)
    if min_section is not None:
        assert min_section == len(clauses) + 2 * min_boolean_loss
        assert all_minimizers_boolean
    return min_section


def check_finite_sections(modulus, best):
    clauses = [tuple(-(i + 1) if value else i + 1 for i, value in enumerate(row))
               for row in TRIPLES]
    instances = 0
    for mask in range(1, 256):
        chosen = [clause for i, clause in enumerate(clauses) if mask >> i & 1]
        section_vs_boolean(chosen, 3, modulus, best)
        instances += 1
    assert section_vs_boolean(clauses, 3, modulus, best) == 10
    overlap = ((1, 2, 3), (-1, 2, 4), (1, -3, -4))
    feasible = 0
    for symbol in range(10):
        for b in (0, 1):
            feasible += section_vs_boolean(overlap, 4, modulus, best, {0: b}, {0: symbol}) is not None
            instances += 1
    assert feasible == 10
    assert section_vs_boolean(overlap, 4, modulus, best, {}, {0: 0, 1: 0}) is None
    return instances + 1


def check_integer_lift():
    for marginals in product(range(-3, 4), repeat=3):
        for free in [(0,) * 6, (-2, 3, 1, -1, 4, -3)]:
            assert project(lift(marginals, free)) == (1, *marginals)


def check_uniform_coordinates():
    cases = 0
    for modulus in (2, 3, 4, 6):
        marginals = (modulus - 1, 0, 1)
        counts = [Counter() for _ in range(10)]
        for free in product(range(modulus), repeat=6):
            vector = tuple(v % modulus for v in lift(marginals, free))
            assert project(vector, modulus) == (1, *marginals)
            for hist, value in zip(counts, vector):
                hist[value] += 1
        assert all(hist == {v: modulus**5 for v in range(modulus)} for hist in counts)
        cases += modulus**6
    return cases


def check_full_projection():
    # The two clauses share all variables, with the second port negated in
    # clause two. Enumerate every binary global section from unique free data.
    free_vectors = list(product((0, 1), repeat=6))
    hist = [Counter(), Counter()]
    for truth in TRIPLES:
        opposite = (truth[0], 1 - truth[1], truth[2])
        fibres = [[tuple(v % 2 for v in lift(t, free)) for free in free_vectors]
                  for t in (truth, opposite)]
        for first, second in product(*fibres):
            hist[0][first] += 1
            hist[1][second] += 1
    normalized = {v for v in product((0, 1), repeat=10) if sum(v) % 2 == 1}
    assert all(set(h) == normalized and set(h.values()) == {64} for h in hist)
    for first in normalized:
        # Over Z/4, extend whole tables at clause one, including non-Boolean
        # entries, by constructing the other clause's matching marginals.
        target = [2 * x + int(i == 0) for i, x in enumerate(first)]
        target[-1] += 1 - sum(target)
        _, a, b, c = project(target)
        second = lift((a, 1 - b, c))
        assert project(second, 4) == (1, a % 4, (1 - b) % 4, c % 4)


def check_half_cases():
    count = 0
    for modulus in (None, 2, 3, 4, 5, 6):
        def residue(x):
            return x if modulus is None else x % modulus
        weights = range(-3, 5) if modulus is None else range(modulus)
        for c in weights:
            other = residue(1 - c)
            if c == 0 or other == 0:
                continue
            for i, j in combinations(range(10), 2):
                marg = [residue(c * a + other * b) for a, b in zip(SYMBOLS[i], SYMBOLS[j])]
                coins = {v for v in marg if v == residue(1 - v)}
                if not coins:
                    def rounded(v):
                        if v in (0, 1):
                            return v
                        return int(v > residue(1 - v))
                    assert tuple(map(rounded, marg)) in (SYMBOLS[i], SYMBOLS[j])
                else:
                    assert c == other and residue(2 * c) == 1
                    differing = sum(a != b for a, b in zip(SYMBOLS[i], SYMBOLS[j]))
                    failure = false_probability(marg)
                    assert failure <= (Fraction(1, 8) if differing == 3 else Fraction(1, 4))
                count += 1
        if modulus in (3, 5):
            half = (modulus + 1) // 2
            vector = [0] * 10
            vector[0] = vector[7] = half
            assert project(vector, modulus) == (1, half, half, half)
    # An additive group of characteristic two with genuine two-symbol
    # tables. Addition is XOR and the distinguished unit is 01.
    for a, b in combinations(SYMBOLS, 2):
        for c in (2, 3):
            marg = [(c if x else 0) ^ ((1 ^ c) if y else 0) for x, y in zip(a, b)]
            assert tuple(v & 1 for v in marg) in (a, b)
    return count


def check_repeated_pin():
    # Pin two distinct symbols at the same base question in two positions.
    left, right = [0] * 10, [0] * 10
    left[1], right[7] = 1, 1
    a, b, c = SYMBOLS[1]
    x, y, z = SYMBOLS[7]
    base0 = [left, lift((a, 1 - b, c))]
    base1 = [right, lift((x, 1 - y, z))]
    for u, v in product(range(2), repeat=2):
        table = {(i, j): s * t for i, s in enumerate(base0[u]) for j, t in enumerate(base1[v])}
        if u == v == 0:
            assert {key: mass for key, mass in table.items() if mass} == {(1, 7): 1}
        for r, s in product(range(3), repeat=2):
            marg = Counter()
            for (i, j), mass in table.items():
                marg[SYMBOLS[i][r] ^ (u == 1 and r == 1),
                     SYMBOLS[j][s] ^ (v == 1 and s == 1)] += mass
            assert {key: val for key, val in marg.items() if val} == {(SYMBOLS[1][r], SYMBOLS[7][s]): 1}


if __name__ == "__main__":
    check_integer_lift()
    for p in (2, 3, 5):
        costs, vectors = check_sparse_vectors(p)
        instances = check_finite_sections(p, costs)
        print(f"F{p}: {vectors} normalized support-one/two vectors, {instances} signed or pinned cases")
    print(f"{check_uniform_coordinates()} finite-ring vectors checked for uniform coordinates")
    check_full_projection()
    check_repeated_pin()
    print(f"all 512 normalized binary tables and {check_half_cases()} integer/modular two-symbol cases passed")
