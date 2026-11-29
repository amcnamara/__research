"""SAT witnesses in the Fourier support of independent four-digit residue tables."""

from collections import Counter
from itertools import combinations, product
from random import Random


def residue_instance(variables, clauses):
    """Return binary dimension, number of logical factors and balanced mask pairs."""
    z = 1
    dimension = variables + len(clauses) + 2
    dummy = 1 << (dimension - 1)
    logical = [(1 << bit, (1 << bit) ^ z) for bit in range(1, dimension - 1)]
    for index, clause in enumerate(clauses):
        if len(clause) != 3 or len({abs(literal) for literal in clause}) != 3:
            raise ValueError("expected a clause on three distinct variables")
        if any(not 1 <= abs(literal) <= variables for literal in clause):
            raise ValueError("variable outside the declared range")
        a, b, c = ((1 << abs(literal)) ^ (z if literal > 0 else 0) for literal in clause)
        gate = 1 << (variables + index + 1)
        # On z=1 these four constraints force gate=a*b and gate*c=0.
        logical.extend(((gate, z ^ a), (gate, z ^ b), (a ^ gate, b), (gate, c)))
    pairs = [(dummy, z), (dummy, dummy ^ z)]
    for a, b in logical:
        pairs.extend(((a, b), (a ^ z, dummy), (b ^ z, dummy)))
    assert all(a and b and a != b for a, b in pairs)
    return dimension, len(logical), pairs


def residue_counts(dimension, pairs):
    counts = [1] + [0]*((1 << dimension) - 1)
    for a, b in pairs:
        counts = [2*mass + counts[index ^ a] + counts[index ^ b]
                  for index, mass in enumerate(counts)]
    return counts


def walsh(values):
    values = list(values)
    stride = 1
    while stride < len(values):
        for start in range(0, len(values), 2*stride):
            for pos in range(start, start + stride):
                a, b = values[pos], values[pos + stride]
                values[pos], values[pos + stride] = a+b, a-b
        stride *= 2
    return values


def check_formula(variables, clauses):
    dimension, logical, pairs = residue_instance(variables, clauses)
    expected = {0}
    for word in range(1 << variables):
        def false(literal):
            value = (word >> (abs(literal) - 1)) & 1
            return value != int(literal > 0)

        if any(all(map(false, clause)) for clause in clauses):
            continue
        character = 1 + (word << 1)
        for i, (a, b, _) in enumerate(clauses):
            if false(a) and false(b):
                character |= 1 << (variables + i + 1)
        expected.add(character)
    counts = residue_counts(dimension, pairs)
    total = 4**len(pairs)
    coefficient = total // 4**(logical + 1)
    spectrum = walsh(counts)
    for chi, value in enumerate(spectrum):
        assert value == (total if chi == 0 else coefficient if chi in expected else 0)
    models = len(expected) - 1
    assert (counts[0] << dimension) == total + coefficient*models
    assert all(value > 0 for value in counts)
    assert all(counts[i] == counts[i ^ 1] for i in range(len(counts))) == (models == 0)
    assert max(abs((x << dimension)-total) for x in counts) == coefficient*models
    return len(counts), models


def antipodal_cycle(half):
    width = 2*half
    edges = [(1 << i, (1 << i) ^ (1 << ((i + 1) % width))) for i in range(width)]
    return width, edges + [(1, 1 << half)]


def check_blocks(half):
    width, pairs = antipodal_cycle(half)
    full = residue_counts(width, pairs)
    assert len(set(full)) == 1
    # Compute Fourier zero sets independently for every subfamily.
    forbidden = []
    for a, b in pairs:
        forbidden.append({x for x in range(1 << width)
                          if (x & a).bit_count() % 2 and (x & b).bit_count() % 2})
    dimensions = Counter()
    for size in range(half + 2):
        for subset in combinations(forbidden, size):
            surviving = set(range(1 << width)).difference(*subset)
            basis = {}
            for x in surviving:
                while x and x.bit_length() in basis:
                    x ^= basis[x.bit_length()]
                if x:
                    basis[x.bit_length()] = x
            dimension = width - len(basis)
            if size <= half:
                assert dimension == 0
            dimensions[size, dimension] += 1
    assert any(k == half + 1 and d > 0 for k, d in dimensions)
    return sum(dimensions.values())


def check_signed_reduction():
    from check_boolean_formulas_in_one_quaternary_tree import score
    from check_printed_four_atom_residue_periods import native_cycle_print
    from solving_one_quaternary_tree_with_shared_leaf_labels import AlignedForestLaw

    dimension, logical, pairs = residue_instance(3, [(1, -2, 3)])
    rows, _, _ = native_cycle_print(dimension, pairs)
    rng = Random(435)
    shuffled = [tuple(rng.sample(row, 3)) for row in rows]
    rng.shuffle(shuffled)
    law = AlignedForestLaw(shuffled)
    assert len(law.roots) == dimension
    total = 4**len(pairs)
    fiber_multiplier = 4**(dimension + 2)
    assert law.count % fiber_multiplier == 0
    correction = (law.count // fiber_multiplier << dimension) - total
    assert correction * 4**(logical + 1) == 7*total
    for rank in (0, law.count//2, law.count-1):
        assert score(rows, law.unrank(rank), law.names) == 0
    return len(rows), law.names, law.count


if __name__ == "__main__":
    rng = Random(14910)
    cases = 0
    counts = Counter()
    corners = tuple(tuple(s*i for s, i in zip(signs, (1, 2, 3)))
                    for signs in product((-1, 1), repeat=3))
    for size in (1, 2, 3, 7, 8):
        for clauses in combinations(corners, size):
            tested, models = check_formula(3, clauses)
            counts[models] += 1
            cases += tested
    for n in (4, 5, 6):
        for _ in range(12):
            rows = [tuple(rng.choice((-1, 1))*i for i in rng.sample(range(1, n+1), 3))
                    for _ in range(4)]
            tested, models = check_formula(n, rows)
            counts[models] += 1
            cases += tested
    print("SAT model counts, formulas and exact Walsh entries", sorted(counts), sum(counts.values()), cases)
    print("Cycle subfamilies, smallest nontrivial block sizes",
          [(check_blocks(d), d+1) for d in range(2, 6)])
    print("One signed clause through the complete reduction (rows, names, count)", check_signed_reduction())
