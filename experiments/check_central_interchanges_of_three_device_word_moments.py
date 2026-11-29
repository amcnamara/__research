"""Exact middle-letter, boundary-commutator and independent-clause-copy controls."""

from collections import Counter
from itertools import product
from math import prod
from random import Random


def apply_word(t, letters, index=0):
    """Walsh flips on a truncated cube, completed separately for each party."""
    sign = 1
    for party, site in reversed(letters):
        neighbor = index ^ (1 << site)
        if neighbor.bit_count() <= t:
            index = neighbor
        elif (party + site) % 2:
            sign = -sign
    return index, sign


def inner(left, right):
    return left[1] * right[1] if left[0] == right[0] else 0


def transfer_controls():
    central = transported = failed_operator_swaps = 0
    for t in (2, 3):
        sites = range(t + 2)
        suffixes = list(product(sites, repeat=t-1))
        for w in suffixes:
            wc = [(2, v) for v in w]
            wa = [(0, v) for v in reversed(w)]
            assert apply_word(t, wc) == apply_word(t, wa)
            for x in sites:
                assert apply_word(t, [(2, x)] + wc) == apply_word(t, [(1, x)] + wc)
                transported += 1
            start, _ = apply_word(t, wc)
            for x, y in product(sites, repeat=2):
                lhs = apply_word(t, [(1, x), (2, y)], start)
                rhs = apply_word(t, [(2, y), (1, x)], start)
                failed_operator_swaps += lhs != rhs
            for z in suffixes:
                zc = [(2, v) for v in z]
                for x, y in product(sites, repeat=2):
                    # Four matrix elements with exactly t operators on each side.
                    # All are read in the genuine completed, finite-dimensional model.
                    initials = []
                    for p, a, q, b in ((2, x, 2, y), (1, x, 2, y),
                                       (2, y, 1, x), (2, y, 2, x)):
                        initials.append(inner(apply_word(t, [(p, a)] + wc),
                                              apply_word(t, [(q, b)] + zc)))
                    counts = Counter(w + (x, y) + z)
                    assert initials == [int(all(v % 2 == 0 for v in counts.values()))] * 4
                    central += 1
    assert failed_operator_swaps > 0
    return transported, central, failed_operator_swaps


def product_controls():
    size = 5
    clauses = [(i, size+(i+shift) % size, 2*size+(i+2*shift) % size)
               for shift in range(5) for i in range(size)]
    assert set(Counter(site for row in clauses for site in row).values()) == {5}
    # Eight equiprobable old words. The C sites are true and the A,B sites
    # read fixed nonzero linear characters of three seed bits.
    def bit(seed, site):
        return 1 if site >= 2*size else (seed & (1 + site % 7)).bit_count() % 2

    def atom(seed, row):
        return sum(bit(seed, v) << i for i, v in enumerate(clauses[row]))

    atoms = [[atom(seed, row) for seed in range(8)] for row in range(len(clauses))]
    indicators = [{a: sum(1 << j for j, b in enumerate(values) if b == a)
                   for a in range(1, 8)} for values in atoms]
    rng = Random(29925)
    examples = conflicts = 0
    all_seeds = list(product(range(8), repeat=3))
    # Read one to four three-copy questions in arbitrary party order, including
    # repeated coordinates and words impossible solely by a shared-site clash.
    for t in range(420):
        rows = [rng.randrange(len(clauses)) for _ in range(3)]
        if t % 3 == 0:
            rows = [rows[0]] * 3
        settings = [rows]
        for _ in range(t % 4):
            settings.append([rng.choice([r for r, c in enumerate(clauses)
                                         if set(c).intersection(clauses[base])])
                             for base in rows])
        chosen = rng.choice(all_seeds)
        answers = [[atoms[r][chosen[j]] for j, r in enumerate(q)] for q in settings]
        if t % 5 == 0:
            j = rng.randrange(3)
            answers[-1][j] = rng.randrange(1, 8)
        slices = [255] * 3
        for q, a in zip(settings, answers):
            for j in range(3):
                slices[j] &= indicators[q[j]][a[j]]
        literal = sum(all(all(atoms[r][s[j]] == a[j] for j, r in enumerate(q))
                          for q, a in zip(settings, answers)) for s in all_seeds)
        assert literal == prod(bits.bit_count() for bits in slices)
        conflicts += literal == 0
        examples += 1
    assert conflicts > 0
    # A repeated row in two copies can receive different valid answers.
    assert any(atoms[0][a] != atoms[0][b] for a, b, _ in all_seeds)
    return len(clauses), examples, len(all_seeds)*examples, conflicts


if __name__ == "__main__":
    print("Suffix transfers, middle-letter identities and failed deeper operator swaps", transfer_controls())
    print("Printed clauses, tensor words, independent raw triples and zero atoms", product_controls())
