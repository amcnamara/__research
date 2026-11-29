"""Exact finite bucket laws and native raw parity fibers of signed guarded circuits."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random

from affine_product_side_search import solve_rows
from boolean_gates_in_four_lift_matchings import guarded_cnf
from check_boolean_gates_in_four_lift_matchings import corrected_rank, literal_system, raw_score


def affine_tests(q):
    """Bit i records whether word i is in one affine bucket."""
    return tuple(sum(1 << x for x in range(1 << q) if (a & x).bit_count() % 2 == b)
                 for a, b in product(range(1 << q), range(2)))


def bucket_levels(tests, full, maximum):
    histogram = Counter({full: 1})
    yield histogram
    for _ in range(maximum):
        following = Counter()
        for previous, count in histogram.items():
            for admitted in tests:
                following[previous & admitted] += count
        histogram = following
        yield histogram


def lex_law(histogram, support, j):
    """Unnormalized probabilities from the entire counted affine hash family."""
    total = sum(histogram.values())
    hits, isolated, returned = Counter(), Counter(), Counter()
    for bucket, multiplicity in histogram.items():
        cell = bucket & support
        if not cell:
            returned[None] += multiplicity
            continue
        lowest = cell & -cell
        returned[lowest] += multiplicity
        if cell == lowest:
            isolated[lowest] += multiplicity
        rest = cell
        while rest:
            bit = rest & -rest
            hits[bit] += multiplicity
            rest ^= bit
    size = support.bit_count()
    scale = 1 << j
    for bit in hits:
        assert hits[bit] * scale == total
        assert isolated[bit] <= returned[bit] <= hits[bit]
        assert isolated[bit] * scale**2 >= total * (scale - size + 1)
        # For the first admitted word only earlier competitors matter.
        previous = (support & (bit-1)).bit_count()
        assert returned[bit] * scale**2 >= total * (scale - previous)
    assert len(hits) == size and sum(returned.values()) == total
    return {bit: F(m, total) for bit, m in returned.items()}, isolated, total


def mixture_check(levels, support, q, fallback=None):
    # This control chooses j uniformly through q+1 and returns a supplied
    # feasible word on an empty bucket. Larger j are also audited separately.
    size = support.bit_count()
    if fallback is None:
        fallback = support & -support
    assert fallback.bit_count() == 1 and fallback & support
    mixed = Counter()
    isolated_level = (size-1).bit_length() + 1
    atom_checks = overspecified = 0
    for j, hist in enumerate(levels):
        distribution, isolated, total = lex_law(hist, support, j)
        if j == isolated_level:
            assert all(8 * size * count >= total for count in isolated.values())
            assert len(isolated) == size
        if j <= q+1:
            for bit, mass in distribution.items():
                output = fallback if bit is None else bit
                mixed[output] += mass / (q+2)
        atom_checks += size
        overspecified += size * (j > q)
    assert sum(mixed.values()) == 1 and len(mixed) == size
    assert all(mass >= F(1, 8 * size * (q+2)) for mass in mixed.values())
    moment = sum(F(1, size**2) / mass for mass in mixed.values())
    assert moment <= 8 * (q+2)
    return atom_checks, overspecified, mixed


def small_supports():
    counts = Counter()
    for q in range(4):
        full = (1 << (1 << q)) - 1
        steps = q+2
        tests = affine_tests(q)
        levels = list(bucket_levels(tests, full, steps))
        if q <= 2:
            for j, histogram in enumerate(levels):
                # Explicit ordered matrices include repeated, zero and dependent rows.
                exhaustive = Counter()
                for rows in product(tests, repeat=j):
                    mask = full
                    for row in rows:
                        mask &= row
                    exhaustive[mask] += 1
                assert histogram == exhaustive
                counts['explicit_matrices'] += sum(exhaustive.values())
        for support in range(1, full+1):
            atoms, overspecified, _ = mixture_check(levels, support, q)
            counts['supports'] += 1
            counts['atom_levels'] += atoms
            counts['j_above_q'] += overspecified
    return dict(counts)


def restricted_tests(encoded):
    """Exact projection of a uniform ambient affine equation onto a short list."""
    span = {0, (1 << len(encoded))-1}  # unrestricted affine right-hand side
    union = 0
    for word in encoded:
        union |= word
    while union:
        bit = union & -union
        column = sum(1 << i for i, word in enumerate(encoded) if word & bit)
        if column not in span:
            span |= {row ^ column for row in span}
        union ^= bit
    return tuple(sorted(span))


def disjoint(rows, errors):
    sites = [abs(lit) for i in errors for lit in rows[i]]
    return len(set(sites)) == len(sites)


def add_directions(origin, directions, coefficients):
    out = origin
    while coefficients:
        bit = coefficients & -coefficients
        out ^= directions[bit.bit_length()-1]
        coefficients ^= bit
    return out


def check_fiber(rows, system, n, errors, known_word, rng):
    marked = set(errors)
    corrected = [(a, b ^ (i in marked)) for i, (a, b) in enumerate(system)]
    origin, basis_by_site = solve_rows(corrected, n)
    free = [i for i, direction in enumerate(basis_by_site) if direction]
    directions = [basis_by_site[i] for i in free]
    free_mask = sum(1 << i for i in free)
    assert len(free) >= 3 and origin & free_mask == 0
    assert all((v & free_mask) == 1 << i for i, v in zip(free, directions))
    assert all(not ((mask & d).bit_count() % 2) for d in directions for mask, _ in system)
    assert raw_score(rows, origin)[1] == errors
    coordinate = sum(1 << j for j, i in enumerate(free) if (known_word >> i) & 1)
    assert add_directions(origin, directions, coordinate) == known_word
    # All rank tapes have equal mass. Enumerate a translated three-bit
    # face and sample the full rank range with one fair integer per draw.
    pivot = rng.getrandbits(len(free))
    trace = set()
    for low in range(8):
        word = add_directions(origin, directions, pivot ^ low)
        assert raw_score(rows, word)[1] == errors
        trace.add(word)
    assert len(trace) == 8
    for _ in range(3):
        word = add_directions(origin, directions, rng.randrange(1 << len(free)))
        assert raw_score(rows, word)[1] == errors
    return len(free)


def guarded_instances():
    rng = Random(792137)
    stats = Counter()
    # Same old variables and one padding bit on both the YES and NO instances.
    for clauses in (((1, 2), (-1, 2)), ((1,), (-1,))):
        variables, padding = 2, 1
        lift, named, evaluate = guarded_cnf(clauses, variables, padding)
        plant = lift.raw_witness(evaluate(0))
        rows = tuple(lift.signed_rows(plant))
        n = 2 * lift.fibers
        assert raw_score(rows, plant)[0] == raw_score(rows, 0)[0] == 0
        system = literal_system(rows)
        assert {n < 0 for row in rows for n in row} == {False, True}
        feasible = []
        nullities = set()
        for word in range(1 << (variables + padding + 1)):
            values = evaluate(word)
            errors = lift.matching(values)
            assert disjoint(rows, errors)
            flag = word >> (variables + padding)
            sat = all(any(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in clauses)
            wanted = word == 0 or bool(flag and sat)
            rank = corrected_rank(system, errors)
            assert (rank is not None) == wanted and (named in errors) == bool(flag)
            stats['gaussian_checks'] += 1
            if rank is None:
                stats['invalid_with_named_row'] += named in errors
                continue
            assert lift.extract(errors) == values
            known = lift.raw_witness(values)
            dimension = check_fiber(rows, system, n, errors, known, rng)
            assert dimension == n-rank == 3*len(lift.gates) + len(lift.occurrences) + 1
            nullities.add(dimension)
            feasible.append(errors)
            stats['fiber_basis_directions'] += dimension
            stats['fiber_face_words'] += 8
            stats['full_rank_draws'] += 3
        assert len(nullities) == 1 and len(set(feasible)) == len(feasible)
        sat_count = sum(all(any(((bits >> (abs(v)-1)) & 1) ^ (v < 0) for v in row)
                            for row in clauses) for bits in range(1 << variables))
        assert len(feasible) == 1 + (1 << padding)*sat_count
        nrows = len(rows)
        # Row zero is the most significant bit for the printed lexicographic order.
        encoded = sorted(sum(1 << (nrows-1-i) for i in errors) for errors in feasible)
        tagged = {i for i, word in enumerate(encoded) if word >> (nrows-1-named) & 1}
        assert F(len(tagged), len(encoded)) == F((1 << padding)*sat_count, len(feasible))
        tests = restricted_tests(encoded)
        support = (1 << len(encoded)) - 1
        q = (len(tests)-1).bit_length()-1  # intrinsic affine dimension of these row words
        levels = list(bucket_levels(tests, support, q+2))
        baseline = sum(1 << (nrows-1-i) for i in lift.matching(evaluate(0)))
        baseline_index = encoded.index(baseline)
        assert baseline_index not in tagged
        _, _, actual = mixture_check(levels, support, q, 1 << baseline_index)
        named_probability = sum(actual[1 << i] for i in tagged)
        assert (named_probability > 0) == bool(sat_count)
        assert named_probability >= F(len(tagged), 8*(q+2)*len(encoded))
        stats['restricted_hash_tests'] += len(tests)
        stats['verified_named_lists'] += len(tagged)
        stats['feasible_lists'] += len(feasible)
        stats['signed_rows'] += len(rows)
    assert stats['invalid_with_named_row'] > 0
    return dict(stats)


if __name__ == '__main__':
    print('Exact affine bucket and per-atom lexicographic bounds', small_supports(), flush=True)
    print('Signed guarded named errors, corrected systems and uniform fiber lifts', guarded_instances(), flush=True)
