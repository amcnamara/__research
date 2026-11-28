"""Check a SAT path with disjoint ternary tables and one fixed adjacent matching."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from check_affine_xor_path_evidence import direct_loss, encode, evidence_rows, image_cases, satisfies
from reading_one_affine_path_syndrome import (
    corner_clause, helper_histograms, integer_masses, parity_odds, physical_extension, switch_clauses,
)


def layers_for_rows(size, rows):
    """Each syndrome has the adjacent pairs (variable copy, check copy) three times."""
    equal_triples = [0b010101 << (6 * i) for i in range(size)]
    matched_pairs = [3 << (2 * j) for j in range(3 * size)]
    used = [0] * size
    checks = []
    for mask, rhs in rows:
        lifted = 0
        while mask:
            low = mask & -mask
            site = low.bit_length() - 1
            assert used[site] < 3
            lifted |= 1 << (6 * site + 2 * used[site] + 1)
            used[site] += 1
            mask ^= low
        checks.append((lifted, rhs))
    return equal_triples, checks, matched_pairs


def lift(word):
    cloned = 0
    while word:
        low = word & -word
        cloned |= 63 << (6 * (low.bit_length() - 1))
        word ^= low
    return cloned


def disjoint(scopes):
    total = 0
    for mask in scopes:
        assert not (mask & total)
        total |= mask
    return total


def check_scopes(triples, checks, pairs):
    formula = disjoint(triples + [mask for mask, _ in checks])
    fixed = disjoint(pairs)
    assert all(mask.bit_count() == 3 for mask in triples)
    assert all(mask.bit_count() in (2, 3) for mask, _ in checks)
    assert all(mask == 3 << (2 * j) for j, mask in enumerate(pairs))
    assert formula & ~fixed == 0 and fixed == (1 << (6 * len(triples))) - 1


def equal(word, masks):
    return all((word & scope) in (0, scope) for scope in masks)


def support_tests():
    counts = Counter()
    for clauses in image_cases():
        variables = sorted({abs(lit) for clause in clauses for lit in clause})
        triples, checks, pairs = layers_for_rows(7 * len(clauses), evidence_rows(clauses))
        check_scopes(triples, checks, pairs)
        intended = set()
        for values in product((0, 1), repeat=len(variables)):
            assignment = dict(zip(variables, values))
            word = lift(encode(clauses, assignment))
            assert word.bit_count() == 18 * len(clauses) + 24 * direct_loss(clauses, assignment)
            assert equal(word, triples) and equal(word, pairs) and satisfies(checks, word)
            intended.add(word)
        # The equal triple and three adjacent pair tests force exactly two six-bit words.
        local = [w for w in range(64) if equal(w, triples[:1]) and equal(w, pairs[:3])]
        assert local == [0, 63]
        feasible = {word for z in range(1 << len(triples)) if satisfies(checks, word := lift(z))}
        assert intended == feasible and len(feasible) == 2 ** len(variables)
        last_sign = {}
        changes = 0
        for clause in clauses:
            for literal in clause:
                negative = literal < 0
                changes += last_sign.get(abs(literal), negative) != negative
                last_sign[abs(literal)] = negative
        minimum = sum(mask & -mask for mask, rhs in checks if rhs)
        assert equal(minimum, triples) and satisfies(checks, minimum)
        assert minimum.bit_count() == 4 * len(clauses) + changes
        assert minimum.bit_count() <= 7 * len(clauses) - len(variables)
        counts['candidates'] += 1 << len(triples)
        counts['formulas'] += 1
    return counts


def check_overlap(common, formula_only, matching_only):
    # Each exclusive region can be collapsed to one point; keep all common atoms.
    left = common + [formula_only, 0]
    right = common + [0, matching_only]
    left_mass, right_mass = sum(left), sum(right)
    p = [Fraction(w, left_mass) for w in left]
    q = [Fraction(w, right_mass) for w in right]
    diagonal = [min(x, y) for x, y in zip(p, q)]
    agreement = sum(diagonal)
    assert agreement == sum(common) / max(left_mass, right_mass)
    # Complete the optimal diagonal by coupling the two disjoint residuals.
    coupling = []
    for i, x in enumerate(p):
        row = [(x - diagonal[i]) * (y - diagonal[j]) / (1 - agreement)
               for j, y in enumerate(q)]
        row[i] += diagonal[i]
        coupling.append(row)
    assert list(map(sum, coupling)) == p and list(map(sum, zip(*coupling))) == q
    assert sum(coupling[i][i] for i in range(len(p))) == agreement
    assert [d / agreement for d in diagonal[:len(common)]] == [w / sum(common) for w in common]

    squared_affinity = Fraction(0)
    products = [a*b for a, b in zip(p, q)]
    for x, y in product(products, repeat=2):
        term = x*y
        root = Fraction(isqrt(term.numerator), isqrt(term.denominator))
        assert root**2 == term
        squared_affinity += root
    assert squared_affinity == sum(common)**2 / (left_mass * right_mass)


def bayes_costs():
    # An independent three-syndrome control enumerates *all* 18-bit path words.
    old_rows = [(7, 1), (3, 0)]
    triples, checks, pairs = layers_for_rows(3, old_rows)
    edges = 6 * len(triples)
    hist = Counter()
    for word in range(1 << edges):
        formula = equal(word, triples) and satisfies(checks, word)
        matching = equal(word, pairs)
        hist[formula, matching, word.bit_count()] += 1
    eligible = [lift(z) for z in range(8) if satisfies(old_rows, z)]
    minimum = min(word.bit_count() for word in eligible)
    assert minimum == min(j for (f, p, j) in hist if f and p) == 6
    assert min(j for (f, p, j) in hist if f) == sum(rhs for _, rhs in checks)
    assert min(j for (f, p, j) in hist if p) == 0
    tests = 0
    for ratio in (Fraction(1, 5), Fraction(1, 32), Fraction(1, 2**89)):
        masses = Counter()
        for (f, p, j), multiplicity in hist.items():
            masses[f, p] += multiplicity * ratio**j
        match_mass = (1 + ratio**2)**len(pairs)
        formula_mass = (1 + ratio**3)**len(triples)
        free = edges - 3 * len(triples) - sum(mask.bit_count() for mask, _ in checks)
        formula_mass *= (1 + ratio)**free
        for mask, rhs in checks:
            w = mask.bit_count()
            formula_mass *= ((1 + ratio)**w + (-1)**rhs * (1 - ratio)**w) / 2
        common = [ratio**word.bit_count() for word in eligible]
        joint = sum(common)
        assert sum(masses.values()) == (1 + ratio)**edges
        assert formula_mass == masses[True, False] + masses[True, True]
        assert match_mass == masses[False, True] + masses[True, True]
        assert joint == masses[True, True]
        check_overlap(common, masses[True, False], masses[False, True])
        for base, cost in ((match_mass, 0), (formula_mass, sum(rhs for _, rhs in checks))):
            assert 0 < joint / base <= len(eligible) * ratio**(minimum - cost)
            tests += 1
    return 1 << edges, tests


def switch_tests():
    m = 32
    cases = ((0, 2, 4, 4, 5, 5, 6, 6), (2, 4, 4, 4, 4, 4, 5, 5))
    atom_tests = phase_tests = 0
    rng = Random(1732)
    for no, counts in enumerate(cases):
        old = [corner_clause(c, c + j) for c, count in enumerate(counts) for j in range(count)]
        guarded = switch_clauses(old, m // 32)
        triples, checks, pairs = layers_for_rows(7 * len(guarded), evidence_rows(guarded))
        check_scopes(triples, checks, pairs)
        edges = 6 * len(triples)
        assert edges == 2730 and pairs[0] == 3
        for bits in product((0, 1), repeat=5):
            assignment = dict(zip(range(1, 5), bits[:4]))
            assignment.update({5 + j: bits[-1] ^ (j % 2) for j in range(m)})
            word = lift(encode(guarded, assignment))
            raw = physical_extension(word, edges, rng)
            syndrome = 0
            for j in range(24):
                syndrome ^= (raw >> (j * edges)) & ((1 << edges) - 1)
            assert syndrome == word
            assert (syndrome & 1) == 1 - assignment[4]
            assert equal(word, triples) and equal(word, pairs) and satisfies(checks, word)
            assert word.bit_count() == 18 * len(guarded) + 24 * direct_loss(guarded, assignment)
            atom_tests += 1
        hist = helper_histograms(old, m // 32)
        assert [min(h) for h in hist] == [m // 32, min(counts)]
        for active in (False, True):
            ratio = parity_odds(Fraction(1, 2**96), active)
            # integer_masses weights source loss j by its argument to the power 4j.
            masses = integer_masses(hist, ratio**6)
            f_bits = (edges + 199) // 200
            # The matching contains zero. Every formula-only word needs at
            # least one odd bit in each of four disjoint checks per clause.
            assert ratio <= Fraction(1, 2**89)
            assert f_bits + edges + 313 * len(guarded) < 89 * 4 * len(guarded)
            assert f_bits + 4 * m + 1 + 62 * m < 89 * 24 * (m // 32)
            assert (masses[no] << (f_bits + 62 * m)) < sum(masses)
            phase_tests += 1
    return edges, atom_tests, phase_tests


if __name__ == '__main__':
    counts = support_tests()
    words, cost_tests = bayes_costs()
    edges, atoms, phases = switch_tests()
    print(f"{counts['candidates']:,} copy-consistent candidates on {counts['formulas']} signed formulas.")
    print(f"{words:,} full path words and {cost_tests} exact layer acceptance inequalities.")
    print("3 exact squared affinities and maximal couplings on the enumerated layer masses.")
    print(f"{edges:,} guarded path edges per promise, {atoms} first-edge assignments and {phases} switch masses.")
