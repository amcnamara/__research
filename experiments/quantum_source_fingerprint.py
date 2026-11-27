"""Integer controls for quantum-valued bent filters and their two-stage decoder."""

from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def character(a, b):
    return -1 if (a & b).bit_count() % 2 else 1


def fwht(values):
    transformed = list(values)
    stride = 1
    while stride < len(transformed):
        for start in range(0, len(transformed), 2 * stride):
            for i in range(start, start + stride):
                lo, hi = transformed[i], transformed[i + stride]
                transformed[i], transformed[i + stride] = lo + hi, lo - hi
        stride *= 2
    return transformed


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def both_transforms(values):
    return list(zip(*(fwht(column) for column in zip(*values))))


def mm_checks():
    rng = Random(7026)
    base_cases = shift_checks = projection_checks = prefix_checks = 0
    # Each state is a signed basis vector on a quantum ancillary qubit.
    alphabet = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    for half_width in (2, 3):
        side = 1 << half_width
        size = side**2
        choices = list(permutations(range(side))) if side == 4 else [
            rng.sample(range(side), side) for _ in range(12)]
        for permutation in choices:
            inverse = [permutation.index(z) for z in range(side)]
            g = [rng.choice((-1, 1)) for _ in range(side)]
            primal = [g[v] * character(u, permutation[v]) for u in range(side) for v in range(side)]
            dual = [g[inverse[z]] * character(w, inverse[z]) for z in range(side) for w in range(side)]
            assert fwht(primal) == [side * sign for sign in dual]
            for z in range(side):
                recovered = sum((dual[z*side] != dual[z*side + (1 << i)]) << i
                                for i in range(half_width))
                assert recovered == inverse[z]
            states = [rng.choice(alphabet) for _ in range(size)]
            # Plant a partly corrupted heavy shift in alternating examples.
            if base_cases % 2 == 0:
                shift = rng.randrange(size)
                for x in range(size):
                    if rng.randrange(8):
                        states[x] = (primal[x ^ shift], 0)
            transformed = both_transforms(states)
            amplitudes = both_transforms([(dual[i]*a, dual[i]*b) for i, (a, b) in enumerate(transformed)])
            correlations = [tuple(sum(primal[x ^ s]*states[x][j] for x in range(size)) for j in (0, 1))
                            for s in range(size)]
            assert amplitudes == [(side*a, side*b) for a, b in correlations]
            assert sum(dot(c, c) for c in correlations) == size**2
            support_size = sum(dot(v, v) > 0 for v in transformed)
            assert max(dot(c, c) for c in correlations) <= size * support_size
            squared_overlaps = sum(dot(a, b)**2 for a, b in product(states, repeat=2))
            assert sum(dot(c, c)**2 for c in correlations) <= size**2 * squared_overlaps
            local = [both_transforms([states[u*side + v] for u in range(side)]) for v in range(side)]
            # With epsilon=1/4, all qualifying shifts must be on the two-stage list.
            candidate_t = {v ^ inverse[z] for v in range(side) for z in range(side)
                           if 64 * dot(local[v][z], local[v][z]) >= side**2}
            for t in range(side):
                h = [tuple(g[inverse[z]]*val for val in local[inverse[z] ^ t][z]) for z in range(side)]
                second_stage = both_transforms(h)
                for a in range(side):
                    c = correlations[a*side+t]
                    assert c == second_stage[a]
                    if 16 * dot(c, c) >= size**2:
                        assert t in candidate_t
                    shift_checks += 1
                assert sum(dot(c, c) for c in second_stage) == side*sum(dot(x, x) for x in h)
                # Project the first half onto any single parity. Exact masses
                # agree with a conditional sum of input Gram entries.
                for row in range(1, side):
                    total = sum(dot(c, c) for c in second_stage)
                    difference = side * sum(dot(h[z], h[z ^ row]) for z in range(side))
                    for bit in (0, 1):
                        marginal = sum(dot(c, c) for a, c in enumerate(second_stage)
                                       if (a & row).bit_count() % 2 == bit)
                        assert 2*marginal == total + (-1)**bit * difference
                        if 16*marginal >= size**2:
                            assert t in candidate_t
                        projection_checks += 1
                for width in range(half_width + 1):
                    prefix_range = 1 << width
                    tail_range = side // prefix_range
                    for prefix in range(prefix_range):
                        actual = sum(dot(c, c) for a, c in enumerate(second_stage)
                                     if a % prefix_range == prefix)
                        gram_sum = sum(character(i ^ j, prefix) *
                                       dot(h[i + prefix_range*q], h[j + prefix_range*q])
                                       for i, j in product(range(prefix_range), repeat=2)
                                       for q in range(tail_range))
                        assert actual == tail_range * gram_sum
                        prefix_checks += 1
            base_cases += 1
    return base_cases, shift_checks, projection_checks, prefix_checks


def nonlinear_gate_graph():
    width = 3
    side = 1 << width
    size = 4 * side**2

    def raw_gates(a):
        v0, v1, v2 = [(a >> i) & 1 for i in range(3)]
        return (v0 & v1) | ((v1 | v2) << 1)

    def split(word):
        return word // (4*side), (word // 4) % side, word % 4

    def swap_pair(z):
        return ((z & 1) << 1) | (z >> 1)

    p = []
    source_phase = []
    for word in range(size):
        u, v, z = split(word)
        p.append(character(u, v) * (-1 if z == 3 else 1))
        source_phase.append(p[-1] * character(u, v) * character(z, raw_gates(v)))
    assert fwht(p) == [2*side * sign for sign in p]
    final = fwht([sign * val for sign, val in zip(p, fwht(source_phase))])
    passing = 0
    # The eight proper raw clauses each exclude exactly one wrong gate row.
    clauses = []
    for gate_index, (i, j) in enumerate([(0, 1), (1, 2)]):
        for b, c in product(range(2), repeat=2):
            gate = (b & c) if gate_index == 0 else (b | c)
            clauses.append(((i, j, 3 + gate_index), (b, c, 1 ^ gate)))
    for s, coefficient in enumerate(final):
        _, a, c = split(s)
        raw_word = a | (swap_pair(c) << width)
        satisfies = all(tuple((raw_word >> i) & 1 for i in sites) != forbidden
                        for sites, forbidden in clauses)
        assert satisfies == (swap_pair(c) == raw_gates(a)) == (coefficient != 0)
        if satisfies:
            assert coefficient**2 * side**2 == size**3
            passing += 1
    return len(clauses), passing, size


def radial_checks():
    palettes = centers = collision_lines = 0
    for q, modulus in [(4, 0b111), (8, 0b1011)]:
        bits = q.bit_length() - 1

        def multiply(a, b):
            result = 0
            while b:
                if b & 1:
                    result ^= a
                a <<= 1
                if a & q:
                    a ^= modulus
                b >>= 1
            return result

        def trace(a):
            value = 0
            for _ in range(bits):
                value ^= a
                a = multiply(a, a)
            assert value in (0, 1)
            return value

        inverse = [None] + [next(b for b in range(1, q) if multiply(a, b) == 1) for a in range(1, q)]
        trace_mask = [sum(trace(multiply(y, 1 << j)) << j for j in range(bits)) for y in range(q)]
        assert sorted(trace_mask) == list(range(q))
        direction = []
        for x, y in product(range(q), repeat=2):
            direction.append(multiply(y, inverse[x]) if x else q if y else None)
        for pair in combinations(range(q*q), 2):
            # Coincidences excluding the two undefined origin values form a
            # projective line with precisely those two points removed.
            a, b = pair
            hits = sum(direction[a ^ s] == direction[b ^ s] for s in range(q*q) if s not in pair)
            assert hits == q-2
            collision_lines += 1
        for negative in combinations(range(q+1), q//2):
            primal = [-1 if line in negative else 1 for line in direction]
            dual = [0] * (q*q)
            for a, b in product(range(q), repeat=2):
                dual[q*trace_mask[a]+trace_mask[b]] = primal[q*b+a]
            assert fwht(primal) == [q * sign for sign in dual]
            # The actual two-Hadamard circuit, including its native anchor comparisons.
            for shift in range(q*q):
                query = [primal[x ^ shift] for x in range(q*q)]
                recovered = fwht([a*b for a, b in zip(fwht(query), dual)])
                assert recovered[shift] == q**3 and sum(v != 0 for v in recovered) == 1
                if shift:
                    assert sum(x == y for x, y in zip(primal, query)) == q*q//2
                centers += 1
            palettes += 1
    return palettes, centers, collision_lines


def two_branch_checks():
    # An exact period in A on a witnessless input is a first-branch certificate.
    # Without one, the actual coset-probe labels are statistically far.
    near_no = far_no = certified_yes = 0
    h, coset = (0, 1), (2, 3)
    for table in product(range(2), repeat=4):
        defects = {s: sum(table[x] != table[x ^ s] for x in range(4)) for s in coset}
        overlap = 0
        for probes in product(range(4), repeat=4):
            masses = [Counter(tuple(table[x ^ b] for x in probes) for b in group) for group in (h, coset)]
            overlap += sum((masses[0] & masses[1]).values())
        total = len(h) * 4**4
        for valid_bits in range(4):
            valid = {s for j, s in enumerate(coset) if valid_bits & (1 << j)}
            invalid = set(coset) - valid
            # Delta = 1/2. Values in "defects" are measured in quarters.
            certificate = any(2*defects[s] < 3 for s in invalid)
            if not valid:
                if min(defects.values()) == 0:
                    assert certificate and overlap == total
                    near_no += 1
                else:
                    assert not certificate and 4*overlap < total
                    far_no += 1
            elif any(defects[s] == 0 for s in valid) and all(defects[s] >= 2 for s in invalid):
                assert not certificate and overlap == total
                certified_yes += 1
    return near_no, far_no, certified_yes


def derivative_marginals():
    # Work with unnormalized integer Walsh sums on six measured bits.
    # Complex signed basis states also exercise the real-overlap identity.
    bits = 6
    size = 1 << bits
    rng = Random(20663)
    masks_checked = prefix_atoms = 0
    for cubic in (False, True):
        dual = []
        for y in range(size):
            u, v = y >> 3, y & 7
            dual.append(character(u, v) * (-1 if cubic and v == 7 else 1))
        assert all(abs(a) == 8 for a in fwht(dual))
        states = []
        for _ in range(size):
            basis = rng.randrange(2)
            phase = rng.choice((1, -1, 1j, -1j))
            states.append(tuple(phase if rank == basis else 0 for rank in range(2)))
        measured = both_transforms([tuple(sign * v for v in row)
                                    for sign, row in zip(dual, both_transforms(states))])
        masses = [int(sum((z.conjugate() * z).real for z in row)) for row in measured]
        assert sum(masses) == size**3
        parities = []
        for mask in range(size):
            derivative = [dual[y] * dual[y ^ mask] for y in range(size)]
            spectrum = fwht(derivative)
            polar_rows = []
            for i in range(bits):
                ei = 1 << i
                row = sum(1 << j for j in range(bits)
                          if derivative[0] * derivative[ei] * derivative[1 << j] *
                          derivative[ei ^ (1 << j)] < 0)
                polar_rows.append(row)
            span = {0}
            for row in polar_rows:
                span.update([s ^ row for s in span])
            assert sum(c != 0 for c in spectrum) == len(span)
            assert all(c == 0 or c*c*len(span) == size**2 for c in spectrum)
            total = 0
            for shift, coefficient in enumerate(spectrum):
                if not coefficient:
                    continue
                assert character(mask, shift) == 1
                gram = sum(character(mask, x) * sum(a.conjugate() * b for a, b in
                           zip(states[x], states[x ^ shift])).real for x in range(size))
                total += coefficient * int(gram)
            parity = sum(character(mask, s) * mass for s, mass in enumerate(masses))
            assert parity == size * total
            parities.append(parity)
            masks_checked += 1
        # A dense readout with repeated linear dependencies allowed.
        forms = [0b111101, 0b011011, 0b100110, 0b110111, 0b101101]
        for length in range(1, len(forms) + 1):
            masks = [0]
            for form in forms[:length]:
                masks.extend([v ^ form for v in masks])
            direct = [0] * len(masks)
            for s, mass in enumerate(masses):
                word = sum((character(form, s) < 0) << j for j, form in enumerate(forms[:length]))
                direct[word] += mass
            for word, weight in enumerate(direct):
                assert len(masks)*weight == sum(character(word, a) * parities[b]
                                                for a, b in enumerate(masks))
                prefix_atoms += 1
    return masks_checked, prefix_atoms


def noisy_translation_checks():
    # Exhaust all four flips in a four-bit bent table. More than one shift
    # can exceed the toy threshold, so compare to the entire accepted set.
    size = 16
    p = [character(x >> 2, x & 3) for x in range(size)]
    total = 0
    for flipped in combinations(range(size), 4):
        noise = [1 if x not in flipped else -1 for x in range(size)]
        center = sum(flipped) % size
        q = [p[x ^ center] * noise[x] for x in range(size)]
        correlations = [sum(q[x] * p[x ^ s] for x in range(size)) for s in range(size)]
        output = fwht([a*b for a, b in zip(p, fwht(q))])
        assert all(4*c == measured for c, measured in zip(correlations, output))
        assert correlations[center] == 8 and 4*output[center]**2 == size**3
        accepted = [s for s, c in enumerate(correlations) if c >= 4]
        assert center in accepted
        assert sum(output[s]**2 for s in accepted) >= size**3//4
        total += 1
    return total


if __name__ == "__main__":
    cases, shifts, projections, prefixes = mm_checks()
    clauses, passing, total = nonlinear_gate_graph()
    print(f"Verified {cases} nonlinear bent tables, {shifts} vector correlations, "
          f"{projections} projected masses, and {prefixes} prefix Gram identities.")
    print(f"Exactly {passing} of {total} measured shifts pass {clauses} true ternaries; "
          "their aggregate sampling mass is one.")
    palettes, centers, lines = radial_checks()
    print(f"Verified {palettes} radial colorings, {centers} exact measured centers, "
          f"and {lines} affine-line collision counts.")
    near_no, far_no, yes = two_branch_checks()
    print(f"Verified the two certificate cases on {near_no} near and {far_no} separated NO controls; "
          f"both certificates fail on all {yes} promised YES controls.")
    masks, atoms = derivative_marginals()
    print(f"Verified {masks} dual derivative ranks and parity observations, "
          f"and {atoms} projected prefix masses on complex preparations.")
    print(f"Verified {noisy_translation_checks()} noisy translations against their native correlation thresholds.")
