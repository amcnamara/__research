"""Boolean-hierarchy paths, globally sound tests, actual trits, and witnesses on affine inputs."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from check_matching_energy_queries_on_sibling_restrictions import sat
from check_passive_reports_of_noisy_physical_witness_parities import fixture
from check_three_gibbs_levels_on_adjacent_sat_restrictions import CORNERS
from equality_of_recoded_physical_measurement_replies import recoded_predicates
from signed_pair_summaries_on_affine_sat import clauses_for
from sound_difference_certificates_for_related_gibbs_queries import (
    affine_categories, equations_from_signed_scopes, nested_branches, padded_source, residue_indicator,
    residue_witness, universal_pad_test,
)
from witness_pencils import gf_mul


def parity(a, b):
    return (a & b).bit_count() % 2


def all_models(rows, variables):
    masks = [(sum(1 << (v-1) for v in row if v > 0), sum(1 << (-v-1) for v in row if v < 0))
             for row in rows]
    return [w for w in range(1 << variables) if all((w & pos) or (~w & neg) for pos, neg in masks)]


def physical_digit(formula, width, matrix, signs, offset, hosts, selectors=()):
    broad, narrow = recoded_predicates(formula, width, matrix, signs, offset)
    pins = [((site,),) for site in selectors] if selectors else [()]
    choices = tuple(int(not any(sat(pin+rows) for pin in pins)) for rows in (broad, narrow))
    answers = tuple((lookup[choices], levels[lookup[choices]]) for _, levels, lookup in hosts)
    assert answers[0][0] == answers[1][0]
    sat.cache_clear()
    return answers[0][0]


def hierarchy(hosts):
    good = (*CORNERS[:-1], CORNERS[0])
    checks = []
    for depth in (2, 4):
        for k in range(depth+1):
            source = nested_branches((good,)*k + (CORNERS,)*(depth-k))
            proper = all(len(row) == 3 and len(set(map(abs, row))) == 3 for row in source.clauses)
            assert proper and sum(x != y for x, y in zip(source.first, source.second)) == 1
            live = tuple(sat(((a,),)+source.clauses) for a in source.selectors)
            assert live == tuple(i <= k for i in range(depth+1))
            digits = tuple(physical_digit(source.clauses, source.variables, matrix, (1,)*len(matrix),
                                          source.offset, hosts, source.selectors)
                           for matrix in (source.first, source.second))
            assert digits == (2-(k+1)//2, 2-k//2)
            assert (digits[0] != digits[1]) == k % 2
            checks.append((depth, k, len(source.clauses), digits))
    for x, y in product(range(3), repeat=2):
        s, t = 2-x, 2-y
        chain = (max(s, t) >= 1, min(s, t) >= 1, max(s, t) == 2 and min(s, t) >= 1, min(s, t) == 2)
        assert tuple(sorted(chain, reverse=True)) == chain and sum(chain) % 2 == (x != y)
    return checks


def padded_controls(hosts):
    yes = tuple(c for c in CORNERS if any((1 >> (abs(v)-1) & 1) == (v > 0) for v in c))
    yes += (yes[0],)
    inputs = [padded_source(rows, 3, 2) for rows in (CORNERS, yes)]
    assert inputs[0].variables == inputs[1].variables
    n = inputs[0].variables
    worlds = [all_models(case.clauses, n) for case in inputs]
    assert [len(names) for names in worlds] == [1, 5]
    assert all(case.fallback in words for case, words in zip(inputs, worlds))
    # Use two old bits, both pad coordinates and the affine constant for the exhaustive marginal.
    positions = (0, 3, *(j-1 for j in inputs[0].free_sites), n)
    bank = [sum((v >> i & 1) << j for i, j in enumerate(positions)) for v in range(32)]
    known = [{} for _ in inputs]
    native = 0
    for k, (case, words) in enumerate(zip(inputs, worlds)):
        for row, sign, offset in product(range(32), (1, 2), range(3)):
            direction = bank[row]
            digit = min((offset+sign*parity(direction, w | (1 << n))) % 3 for w in words)
            known[k][row, sign, offset] = digit
            if row in (0, 5, 15, 19, 26) and (sign, offset) in ((1, 0), (2, 1)):
                assert physical_digit(case.clauses, n, (direction,), (sign,), offset, hosts) == digit
                native += 2
    counts = Counter()
    for x, t, a, sign, b in product(range(32), range(32), (0, 1), (1, 2), range(3)):
        y = x ^ (t if a else 0)
        protected = bool(x & 12 and y & 12)
        single, many = (table[x, sign, b] != table[y, sign, b] for table in known)
        assert not (protected and many)
        counts['total'] += 1
        counts['protected'] += protected
        counts['singleton'] += single
        counts['protected_singleton'] += (protected and single)
    assert F(counts['singleton'], counts['total']) == F(1, 4)
    assert F(counts['protected_singleton'], counts['total']) == F(9, 64)
    return tuple(counts.values()), [len(c.clauses) for c in inputs], native


def image_table(rows, dimension):
    return {sum(parity(v, y) << i for i, v in enumerate(rows)) for y in range(1 << dimension)}


def all_exteriors():
    translates = sets = 0
    for rows in combinations(range(1, 16), 4):
        if not universal_pad_test(rows):
            continue
        sets += 1
        image = image_table(rows, 4)
        for base, negatives in product(range(16), repeat=2):
            reduced = {(v ^ base ^ negatives).bit_count() % 3 for v in image}
            assert len(reduced) == 3
            translates += 1
    # Cubing in F16: the 16 rows occupy only nine binary pad coordinates.
    rows = tuple(1 | (x << 1) | (gf_mul(gf_mul(x, x, 19), x, 19) << 5) for x in range(16))
    assert universal_pad_test(rows)
    image = image_table(rows, 9)
    remaining = set(range(1 << 16))
    cosets = 0
    while remaining:
        point = next(iter(remaining))
        coset = {point ^ v for v in image}
        assert {v.bit_count() % 3 for v in coset} == {0, 1, 2}
        remaining.difference_update(coset)
        cosets += 1
    assert len(image)*cosets == 1 << 16
    return sets, translates, len(image), cosets


def sparse_indicators():
    rng = Random(449821)
    coefficients = witnesses = failures = 0
    for _ in range(220):
        m = rng.randrange(7)
        d = rng.randrange(1, 14)
        rows = tuple(rng.getrandbits(m) for _ in range(d))
        base = tuple(rng.randrange(2) for _ in rows)
        signs = tuple(1+rng.randrange(2) for _ in rows)
        b = rng.randrange(3)
        values = [(b+sum(r*(c ^ parity(x, y)) for r, c, x in zip(signs, base, rows))) % 3
                  for y in range(1 << m)]
        if universal_pad_test(rows) and d >= 2:
            assert set(values) == {0, 1, 2}
        for target in range(3):
            indicator = residue_indicator(rows, base, signs, b, target)
            for y, value in enumerate(values):
                evaluation = sum((-v if parity(k, y) else v) for k, v in indicator.items())
                assert evaluation % 3 == (value == target)
                coefficients += 1
            found = residue_witness(m, rows, base, signs, b, target)
            if target in values:
                assert found is not None and values[found] == target
                witnesses += 1
            else:
                assert found is None
                failures += 1
    return coefficients, witnesses, failures


def affine_readout(hosts):
    rng = Random(44611)
    comparisons = returned = physical = 0
    for i in range(125):
        n = rng.randrange(3, 8)
        scopes = tuple(rng.sample(list(combinations(range(1, n+1), 3)), k=rng.randrange(1, min(8, n-1))))
        charges = rng.getrandbits(len(scopes))
        formula = tuple(clauses_for(scopes, charges))
        models = all_models(formula, n)
        literal_rows = [tuple(rng.sample(row, 3)) for row in formula]
        rng.shuffle(literal_rows)
        equations = equations_from_signed_scopes(literal_rows, n)
        assert sorted(models) == [w for w in range(1 << n) if all(parity(mask, w) == b for mask, b in equations)]
        d = rng.randrange(1, 10)
        matrix = tuple(rng.getrandbits(n+1) for _ in range(d))
        t, a = rng.getrandbits(n+1), rng.getrandbits(d)
        other = tuple(row ^ (t if a >> j & 1 else 0) for j, row in enumerate(matrix))
        signs = tuple(1+rng.randrange(2) for _ in range(d))
        b = rng.randrange(3)
        for tested in (matrix, other):
            attained = affine_categories(n, equations, tested, signs, b)
            def value(w):
                return (b+sum(r*parity(x, w | (1 << n)) for r, x in zip(signs, tested))) % 3
            assert set(attained) == {value(w) for w in models}
            assert all(w in models and value(w) == y for y, w in attained.items())
            if i < 8:
                assert physical_digit(formula, n, tested, signs, b, hosts) == min(attained, default=2)
                physical += 2
            comparisons += 1
            returned += len(attained)
    return comparisons, returned, physical


def local_tables():
    counts = Counter()
    for bits in range(256):
        formula = [row for i, row in enumerate(CORNERS) if bits >> i & 1]
        actual = set(all_models(formula, 3))
        affine = all((x ^ y ^ z) in actual for x in actual for y in actual for z in actual)
        try:
            equations = equations_from_signed_scopes(formula, 3)
        except ValueError:
            assert not affine
            counts['nonaffine'] += 1
        else:
            assert affine and actual == {w for w in range(8) if all(parity(w, a) == b for a, b in equations)}
            counts['affine'] += 1
    return counts


if __name__ == '__main__':
    hosts = [fixture(dec) for dec in (False, True)]
    print('Proper branch counts and both native category paths', hierarchy(hosts), flush=True)
    print('Singleton and padded comparisons, proper row counts, native reads', padded_controls(hosts), flush=True)
    print('Separated columns, signed exteriors, high-width image and cosets', all_exteriors(), flush=True)
    print('Ternary indicator evaluations, found words and certified absences', sparse_indicators(), flush=True)
    print('Affine-system queries, original verified witnesses and both physical readouts',
          affine_readout(hosts), flush=True)
    print('Signed ternary scope recognizer', local_tables(), flush=True)
