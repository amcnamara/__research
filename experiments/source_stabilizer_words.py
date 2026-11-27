"""Exact signed Pauli projector and true-3SAT word controls."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


# A Pauli (p, x, z) represents i**p X**x Z**z. Amplitudes are Gaussian integers.
UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))
ZERO = (0, 0)


def parity(word):
    return word.bit_count() % 2


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def weight(a):
    return a[0] ** 2 + a[1] ** 2


def compose(left, right):
    p, x, z = left
    q, u, v = right
    return (p + q + 2 * parity(z & u)) % 4, x ^ u, z ^ v


def act(pauli, state):
    p, x, z = pauli
    return [
        multiply(UNITS[(p + 2 * parity(z & (target ^ x))) % 4], state[target ^ x])
        for target in range(len(state))
    ]


def project_basis(generators, word, n):
    state = [ZERO] * (1 << n)
    state[word] = (1, 0)
    for generator in generators:
        transformed = act(generator, state)
        state = list(map(add, state, transformed))
    return state


def group_sum(group, word, n):
    state = [ZERO] * (1 << n)
    for p, x, z in group:
        j = word ^ x
        state[j] = add(state[j], UNITS[(p + 2 * parity(z & word)) % 4])
    return state


def span(masks):
    result = {0}
    for mask in masks:
        result |= {v ^ mask for v in result}
    return result


def marginal(state, measured):
    masses = {}
    for word, amplitude in enumerate(state):
        if amplitude != ZERO:
            key = word & measured
            masses[key] = masses.get(key, 0) + weight(amplitude)
    norm = sum(masses.values())
    return {word: Fraction(mass, norm) for word, mass in masses.items()}


def five_wire_checks():
    n = 5
    ident = (0, 0, 0)
    # Y_0 X_2 Z_1 and Z_0 X_1 commute. Their products with the
    # diagonal constraints still have X components, hiding both constraints.
    a = (1, 0b00101, 0b00011)
    b = (0, 0b00010, 0b00001)
    diagonal_a = (2, 0, 0b00101)  # x_0 XOR x_2 = 1
    diagonal_b = (0, 0, 0b11000)  # x_3 XOR x_4 = 0
    original = (a, compose(a, diagonal_a), b, compose(b, diagonal_b))
    basis_checks = subset_checks = coset_checks = coherent_checks = 0

    for signs in range(16):
        gens = [((p + 2*((signs >> i) & 1)) % 4, x, z) for i, (p, x, z) in enumerate(original)]
        group = {ident}
        for generator in gens:
            assert generator[1] and compose(generator, generator) == ident
            assert all(compose(g, generator) == compose(generator, g) for g in group)
            group |= {compose(generator, g) for g in group}
        assert len(group) == 16 and (2, 0, 0) not in group
        diagonal = [g for g in group if not g[1]]
        assert len(diagonal) == 4 and all(g[0] in (0, 2) for g in diagonal)
        assert compose(gens[0], gens[1]) in diagonal
        assert compose(gens[2], gens[3]) in diagonal

        feasible = {w for w in range(1 << n) if all(parity(z & w) == p // 2 for p, _, z in diagonal)}
        assert len(feasible) == 8
        vectors = {}
        for word in range(1 << n):
            state = project_basis(gens, word, n)
            assert state == group_sum(group, word, n)
            assert any(v != ZERO for v in state) == (word in feasible)
            if word in feasible:
                assert all(act(g, state) == state for g in gens)
                expected_support = {word ^ x for _, x, _ in group}
                assert {j for j, v in enumerate(state) if v != ZERO} == expected_support
                assert {weight(state[j]) for j in expected_support} == {16}
                vectors[word] = state
            basis_checks += 1

        for measured in range(1 << n):
            projected = {w & measured for w in feasible}
            translations = span([x & measured for _, x, _ in gens])
            # Isolate diagonal products which survive after hiding all other wires.
            visible_diagonal = [g for g in diagonal if g[2] & ~measured == 0]
            predicted = {
                w for w in range(1 << n) if w & ~measured == 0
                and all(parity(z & w) == p // 2 for p, _, z in visible_diagonal)
            }
            assert projected == predicted
            observed_cosets = set()
            for word, state in vectors.items():
                expected_coset = frozenset((word & measured) ^ t for t in translations)
                law = marginal(state, measured)
                assert set(law) == expected_coset and set(law.values()) == {Fraction(1, len(translations))}
                observed_cosets.add(expected_coset)
                subset_checks += 1
            assert len(projected) == len(observed_cosets) * len(translations)
            assert set().union(*observed_cosets) == projected
            coset_checks += len(observed_cosets)

        # On wires 0, 2 and 3 both cosets can receive different probabilities.
        measured = 0b01101
        first = min(vectors)
        second = next(w for w in vectors if (w ^ first) & 0b01000)
        coherent = [add(u, multiply((1, 2), v)) for u, v in zip(vectors[first], vectors[second])]
        assert all(act(g, coherent) == coherent for g in gens)
        law = marginal(coherent, measured)
        assert set(law.values()) == {Fraction(1, 12), Fraction(5, 12)}
        assert sum(v for w, v in law.items() if (w ^ first) & 0b01000 == 0) == Fraction(1, 6)
        assert sum(v for w, v in law.items() if (w ^ first) & 0b01000) == Fraction(5, 6)
        coherent_checks += 1
    return basis_checks, subset_checks, coset_checks, coherent_checks


def harmonic_checks():
    checked_cosets = checked_words = 0
    for blocks in (1, 2, 3):
        # Block i has two disjoint positive 3-ORs. Each X swap flips one
        # coordinate in both triples. Their three relative bits index cosets.
        clauses = []
        swaps = []
        for block in range(blocks):
            base = 6 * block
            clauses.extend((7 << base, 7 << (base + 3)))
            swaps.extend((1 << (base + j)) | (1 << (base + 3 + j)) for j in range(3))
        clauses.append(0b001011)  # x_0 OR x_3 OR x_1, on three distinct sites
        assert all(mask.bit_count() == 3 for mask in clauses)
        assert set().union(*({j for j in range(6 * blocks) if c & (1 << j)} for c in clauses)) == set(range(6 * blocks))
        orbit = span(swaps)
        quotient_size = 1 << (3 * blocks)
        assert len(orbit) == quotient_size
        scores = []
        for syndrome in range(quotient_size):
            base = sum(((syndrome >> (3*i)) & 7) << (6*i) for i in range(blocks))
            total = sum(sum(int((base ^ offset) & clause == 0) for clause in clauses) for offset in orbit)
            mean = Fraction(total, len(orbit))
            assert mean == Fraction(blocks, 4) + (Fraction(1, 4) if syndrome & 1 == 0 else 0)
            scores.append(mean)
        # Exact Walsh spectrum on the entire quotient, by a butterfly transform.
        spectrum = list(scores)
        step = 1
        while step < quotient_size:
            for start in range(0, quotient_size, 2 * step):
                for i in range(start, start + step):
                    u, v = spectrum[i], spectrum[i + step]
                    spectrum[i], spectrum[i + step] = u + v, u - v
            step *= 2
        assert [i for i, value in enumerate(spectrum) if value] == [0, 1]
        assert spectrum[1] == Fraction(quotient_size, 8)
        checked_cosets += quotient_size
        checked_words += len(orbit) * quotient_size
    return checked_cosets, checked_words


def shortest_zero_subset(columns):
    # Empty is always the minimum at syndrome zero, so track nonempty returns
    # separately. Take the snapshot before adding a column to avoid reusing it.
    reachable = {0: 0}
    shortest = None
    for i, column in enumerate(columns):
        for old_syndrome, old_mask in tuple(reachable.items()):
            new_syndrome = old_syndrome ^ column
            mask = old_mask | (1 << i)
            if new_syndrome == 0 and (shortest is None or mask.bit_count() < shortest.bit_count()):
                shortest = mask
            previous = reachable.get(new_syndrome)
            if previous is None or mask.bit_count() < previous.bit_count():
                reachable[new_syndrome] = mask
    return shortest


def binary_collision_checks():
    matrices = radii = dependencies = 0
    for d in range(4):
        for width in range(6):
            for columns in product(range(1 << d), repeat=width):
                # Independent exhaustive subset enumeration gives the true distance
                # and every Hamming ball's full list of syndromes.
                syndromes = [0]
                for column in columns:
                    syndromes.extend([s ^ column for s in syndromes])
                zero_masks = [i for i in range(1, len(syndromes)) if syndromes[i] == 0]
                shortest = shortest_zero_subset(columns)
                assert (shortest is None) == (not zero_masks)
                if shortest is not None:
                    distance = min(i.bit_count() for i in zero_masks)
                    assert shortest in zero_masks and shortest.bit_count() == distance
                    dependencies += 1
                else:
                    distance = 2 * width + 1  # Greater than every tested 2q.
                for q in range(width + 1):
                    ball = [s for subset, s in enumerate(syndromes) if subset.bit_count() <= q]
                    volume = sum(comb(width, i) for i in range(q + 1))
                    assert len(ball) == volume
                    assert (len(set(ball)) == volume) == (distance > 2*q)
                    if distance > 2*q:
                        assert volume <= 1 << d
                    if volume > 1 << d:
                        assert shortest is not None and shortest.bit_count() <= 2*q
                    radii += 1
                matrices += 1
    return matrices, radii, dependencies


def affine_collision_checks():
    # On the signed envelope wire 3 is wire 0 XOR offset. The six other
    # clause ports 4..9 move freely in T0. Two further moves define T/T0.
    nuisance_moves = [1 << j for j in range(4, 10)]
    coarse_moves = [(1 << 0) | (1 << 2) | (1 << 3), (1 << 1) | (1 << 2)]
    generators = nuisance_moves + coarse_moves
    directions = nuisance_moves + [0b1001, 0b0010, 0b0100]
    orbit = span(nuisance_moves)
    clauses = ((3, 4, 5), (1, 6, 7), (2, 8, 9), (0, 4, 5))
    masks = [sum(1 << j for j in clause) for clause in clauses]
    unions = [0]
    for mask in masks:
        unions.extend([u | mask for u in unions])
    logical = [
        u for u in range(1 << 10)
        if all(parity(u & t) == 0 for t in generators) and any(parity(u & v) for v in directions)
    ]
    # Independently cover every nonconstant measured logical, including those
    # having different representatives on the signed affine envelope.
    clause_distance = min(s.bit_count() for s, covered in enumerate(unions)
                          if any(u & ~covered == 0 for u in logical))
    assert clause_distance == 3
    cases = witnesses = cancellations = 0
    for offset, signs, disagree in product(range(2), range(8), range(2)):
        stabilizers = [(2*offset, 0, 0b1001)] + [(0, t, 0) for t in generators]
        assert all(compose(a, b) == compose(b, a) for a, b in combinations(stabilizers, 2))
        # Three literal signs vary independently; the fourth clause either adds
        # or cancels the first clause's nonconstant harmonic after wire 3 is
        # replaced by wire 0 XOR offset.
        forbid = [(signs >> j) & 1 for j in range(3)]
        forbid.append(forbid[0] ^ offset ^ disagree)
        means = []
        for y in range(8):
            base = y | (((y & 1) ^ offset) << 3)
            assert parity(base & 0b1001) == offset
            total = 0
            for t in orbit:
                word = base ^ t
                total += sum((word & mask) == (f << clause[0]) for mask, clause, f in zip(masks, clauses, forbid))
            means.append(Fraction(total, len(orbit)))
        spectrum = [sum(value * (-1)**parity(mask & y) for y, value in enumerate(means)) / 8 for mask in range(8)]
        surviving = [mask for mask in range(1, 8) if spectrum[mask]]
        assert surviving == ([1, 2, 4] if not disagree else [2, 4])
        reps = {1: 1 << 3, 2: 1 << 1, 4: 1 << 2}
        assert all(any(reps[m] & ~clause == 0 for clause in masks) for m in surviving)
        for m in surviving:
            # The two characters can differ by the constant sign on this affine set.
            for y in range(8):
                w = y | (((y & 1) ^ offset) << 3)
                assert parity(reps[m] & w) == (parity(m & y) ^ (offset if m == 1 else 0))
        labels = [sum(parity(reps[m] & t) << j for j, t in enumerate(coarse_moves)) for m in surviving]
        witness = shortest_zero_subset(labels)
        if not disagree:
            assert witness == 0b111
            z = 0
            for i, m in enumerate(surviving):
                if witness & (1 << i):
                    z ^= reps[m]
            assert z in logical and z & ~unions[0b0111] == 0
            assert all(compose((0, 0, z), g) == compose(g, (0, 0, z)) for g in stabilizers)
            assert witness.bit_count() == clause_distance
            witnesses += 1
        else:
            assert witness is None
            cancellations += 1
        cases += 1
    return cases, witnesses, cancellations


def local_comparison_checks():
    # Three disjoint printed scopes have independent fair bits under the reference.
    # The proposed law has a non-affine positive density and identical two-scope marginals.
    masks = (0b000000111, 0b000111000, 0b111000000)
    directions = (0b001001001, 0b010010010)
    weights = [3 + sum((-1)**((word & v).bit_count()) for v in directions)
               for word in range(512)]
    assert set(weights) == {1, 3, 5}
    pairs = [a | b for i, a in enumerate(masks) for b in masks[i:]]
    checked = 0
    for character in range(512):
        if not any(character & ~joint == 0 for joint in pairs):
            continue
        ref = sum((-1)**((word & character).bit_count()) for word in range(512))
        alt = sum(w * (-1)**((word & character).bit_count()) for word, w in enumerate(weights))
        assert alt == 3*ref
        checked += 1
    # Pin the first site's value. Its clause's conditional mean is 1/4 or 0.
    # The other two each have conditional mean 1/8. Scale R by four.
    residual = [4*sum((word & m) == 0 for m in masks) - (1 + int((word & 1) == 0))
                for word in range(512)]
    for order in (1, 2):
        assert sum(w * r**order for w, r in zip(weights, residual)) == 3*sum(r**order for r in residual)
    assert sum(w * r**3 for w, r in zip(weights, residual)) != 3*sum(r**3 for r in residual)
    return checked


if __name__ == "__main__":
    bases, marginals, cosets, superpositions = five_wire_checks()
    harmonic_cosets, words = harmonic_checks()
    print(f"Verified {bases} signed basis projections, {marginals} projected marginals and {cosets} feasible cosets.")
    print(f"Verified {superpositions} coherent two-coset states with weights 1/6 and 5/6.")
    print(f"Verified rank-one proper-3SAT harmonics on {harmonic_cosets} cosets covering {words} words.")
    matrices, radii, deps = binary_collision_checks()
    print(f"Verified {matrices} binary matrices, {radii} Hamming balls and {deps} shortest nonempty dependencies.")
    affine, witnesses, cancelled = affine_collision_checks()
    print(f"Verified {affine} affine signed cases, {witnesses} three-clause logicals and {cancelled} cancelling cases.")
    print("Verified", local_comparison_checks(), "two-scope characters and the residual second moment of a non-affine law.")
