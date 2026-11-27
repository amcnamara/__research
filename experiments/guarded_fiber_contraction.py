"""Exact controls for contracting the private NAE square and reference defects."""

from collections import Counter
from itertools import product
from math import prod

from contextual_plane_relaxation import nae_failure, split_clauses

BITS = (0, 1)
TRIPLES = tuple(product(BITS, repeat=3))
SCOPES = ((0, 1, 2), (3, 4, 5), (6, 7, 8),
          (0, 3, 6), (1, 4, 7), (2, 5, 8))
GUARDS = tuple((scope, forbidden) for number, scope in enumerate(SCOPES)
               for forbidden in TRIPLES if sum(forbidden) % 2 != (number == 5))


def row_cost(row, helper, reference):
    a, b, c = row
    return nae_failure((a, b, helper)) + nae_failure((1-helper, c, reference))


def guard_masses(numer, denom):
    """Integer weight scale denom**8, including all seven private helpers."""
    def mass(cost, count):
        return numer**cost * denom**(count-cost)

    local = {(row, ref): sum(mass(row_cost(row, s, ref), 2) for s in BITS)
             for row in TRIPLES for ref in BITS}
    result = {}
    for six in product(BITS, repeat=6):
        splits = [split_clauses(six, h) for h in TRIPLES]
        for refs in product(BITS, repeat=4):
            total = sum(prod(local[row, ref] for row, ref in zip(rows, refs))
                        for rows in splits)
            result[six, refs] = total
            # Enumerate all seven helpers independently of the elimination.
            counts = Counter(sum(row_cost(row, s, r) for row, s, r in zip(rows, ss, refs))
                             for rows in splits for ss in product(BITS, repeat=4))
            assert total == sum(count * mass(cost, 8) for cost, count in counts.items())
    return result


def check_xor_packets(masses):
    parity_mass = [prod(value for word, value in masses.items() if sum(word) % 2 == parity)
                   for parity in BITS]
    for assignment in TRIPLES:
        parity = sum(assignment) % 2
        for forbidden_parity in BITS:
            actual = prod(masses[tuple(a ^ b for a, b in zip(assignment, forbidden))]
                          for forbidden in TRIPLES if sum(forbidden) % 2 == forbidden_parity)
            assert actual == parity_mass[parity ^ forbidden_parity]
    for a, b in product(BITS, repeat=2):
        correct, wrong = ((a, b, a ^ b ^ error) for error in BITS)
        a0, a1 = (prod(masses[tuple(i ^ j for i, j in zip(z, f))]
                       for f in TRIPLES if sum(f) % 2) for z in (correct, wrong))
        assert a0**2 + a1**2 == sum(v**2 for v in parity_mass)
        assert a0*a1 == prod(parity_mass)


def guard_words():
    out = []
    counts = Counter()
    for square in product(BITS, repeat=9):
        guards = [tuple(square[j] ^ u for j, u in zip(scope, forbidden))
                  for scope, forbidden in GUARDS]
        failures = guards.count((0, 0, 0))
        counts[failures] += 1
        out.append(guards)
    assert counts == {1: 96, 3: 320, 5: 96}
    return out


def block_mass(table, old, refs, words):
    return sum(prod(table[old + guard, r] for guard, r in zip(guards, refs))
               for guards in words)


def check_square_fourier(table, old, words, even, odd):
    # Unnormalized Walsh transform with bit 0 the first square entry.
    masses = [0]*512
    for label, guards in zip(product(BITS, repeat=9), words):
        mask = sum(value << i for i, value in enumerate(label))
        masses[mask] = prod(table[old+guard, (0,)*4] for guard in guards)
    for i in range(9):
        step = 1 << i
        for mask in range(512):
            if not mask & step:
                a, b = masses[mask], masses[mask | step]
                masses[mask], masses[mask | step] = a+b, a-b
    expected = [0]*512
    for u in range(64):
        mask = 0
        for i, scope in enumerate(SCOPES):
            if u >> i & 1:
                for j in scope:
                    mask ^= 1 << j
        size = u.bit_count()
        value = (odd+even)**(6-size)*(odd-even)**size - (odd-even)**(6-size)*(odd+even)**size
        expected[mask] = 8*(-1 if u >> 5 else 1)*value
    assert masses == expected
    assert sum(bool(v) for v in masses) <= 22


def check_square():
    words = guard_words()
    common_refs = [(0,)*4]*24
    for numer, denom in ((0, 1), (1, 2)):
        table = guard_masses(numer, denom)
        masses = {}
        for old in TRIPLES:
            even, odd = (prod(table[old + u, (0,)*4] for u in TRIPLES if sum(u) % 2 == s)
                         for s in BITS)
            masses[old] = 96*even*odd**5 + 320*even**3*odd**3 + 96*even**5*odd
            assert masses[old] == block_mass(table, old, common_refs, words)
            check_square_fourier(table, old, words, even, odd)
        check_xor_packets(masses)
        check_xor_packets({tuple(1-b for b in old): weight for old, weight in masses.items()})
        if numer == 0:
            assert masses[(0, 0, 0)] == 0
            assert masses[(0, 0, 1)] == 456311900350638858240
            assert masses[(0, 1, 1)] == 14492808370694508280068853324800
            assert len(set(masses.values())) == 6
        else:
            assert len(set(masses.values())) == 6
            mixed = [tuple((i*7+j*3+i//5) % 2 for j in range(4)) for i in range(24)]
            for old in TRIPLES:
                base = block_mass(table, old, mixed, words)
                for i, j in ((0, 0), (8, 3), (17, 1), (23, 2)):
                    changed = mixed.copy()
                    changed[i] = tuple(v ^ (k == j) for k, v in enumerate(changed[i]))
                    modified = block_mass(table, old, changed, words)
                    assert base <= modified*2 and modified <= base*2
    return len(words)


def components(mask, edges):
    active = {i for i in range(6) if mask >> i & 1}
    result = []
    while active:
        stack = [active.pop()]
        component = set(stack)
        while stack:
            i = stack.pop()
            for a, b in edges:
                if i == a or i == b:
                    j = a ^ b ^ i
                    if j in active:
                        active.remove(j)
                        stack.append(j)
                        component.add(j)
        result.append(sum(1 << i for i in component))
    return result


def check_charts():
    # Small cyclic host with two independent block fields, including a 3-clique.
    from fractions import Fraction
    temperature = Fraction(1, 4)
    edges = [(i, (i+1) % 6) for i in range(6)]
    host = edges + [(0, 2), (3, 5)]
    tables = [(1, 3, 2, 4, 3, 1, 4, 2), (4, 2, 2, 3, 1, 2, 4, 1)]

    def weight(mask):
        boundary = sum(((mask >> a) ^ (mask >> b)) & 1 for a, b in edges)
        return tables[0][mask % 8]*tables[1][mask // 8]*temperature**(9*boundary)

    weights = [weight(mask) for mask in range(64)]
    sewn = Counter()
    for c in BITS:
        anchor = 63*c
        gas_weight = discarded = 0
        for s in range(64):
            parts = components(s, host)
            if any(p.bit_count() > 3 for p in parts):
                continue
            ratio = prod((weights[anchor ^ p]/weights[anchor] for p in parts), start=1)
            assert ratio == weights[anchor ^ s]/weights[anchor]
            gas_weight += ratio
            canonical = int((anchor ^ s).bit_count() > 3)
            if canonical == c:
                sewn[anchor ^ s] += ratio*weights[anchor]
            else:
                discarded += ratio
        assert discarded <= 2**6 * (temperature**5)**3
        assert gas_weight >= 1
    assert [sewn[mask] for mask in range(64)] == weights


if __name__ == "__main__":
    print("Square words, two temperatures, 16 reference patterns per guard:", check_square(), 2, 16)
    check_charts()
    print("Exact square-frequency comparisons: 8192; XOR parity translations: 64")
    print("Mixed-reference single-flip comparisons: 32; two-chart native weights: 64")
