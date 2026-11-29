"""Compare dense measured parities with their rank-sized sets of unary/pair representatives."""

from itertools import combinations
from random import Random

from check_conditioning_native_moments_on_regular_pivots import representation_table
from conditional_implication_moments import solve_gf2
from shared_quantum_phases import homogeneous_kernel, linear_combination


def character_queries(trial_count=90):
    rng = Random(258921)
    triples = [(0, 1, 2), (1, 3, 4), (1, 5, 6), (2, 7, 8), (5, 9, 10), (7, 11, 12),
               (7, 13, 14), (12, 15, 16), (13, 17, 18), (15, 19, 20), (21, 22, 23)]
    rows = [sum(1 << v for v in row) for row in triples]
    signs = [rng.randrange(2) for _ in rows]
    boundaries, phases = representation_table(rows, signs)
    row_set = {mask: i for i, mask in enumerate(boundaries)}
    assert len(row_set) == len(boundaries)
    measurements = conditional_values = identified = 0
    largest_support = largest_proxy = 0
    low = [1 << j for j in range(24)] + [(1 << a) | (1 << b) for a, b in combinations(range(24), 2)]
    for _ in range(trial_count):
        t = rng.randrange(1, 5)
        probes = [rng.choice(boundaries) ^ rng.choice(low) for _ in range(t)]
        span = {linear_combination(probes, label) for label in range(1 << t)}
        true_rank = len(span).bit_length() - 1
        largest_support = max(largest_support, max(v.bit_count() for v in span))
        hits = {}
        for q in low:
            candidates = [v for v in span if (v ^ q) in row_set]
            if candidates:
                v = rng.choice(candidates)
                hits[q] = v, row_set[v ^ q]
        ordered_hits = list(hits.items())
        rng.shuffle(ordered_hits)
        basis = []
        leading = {}
        for q, (v, selected) in ordered_hits:
            residual, combo = v, 0
            while residual:
                j = residual.bit_length() - 1
                if j not in leading:
                    fresh = 1 << len(basis)
                    basis.append((q, v, selected))
                    leading[j] = residual, combo ^ fresh
                    break
                mask, witness = leading[j]
                residual ^= mask
                combo ^= witness
        assert len(basis) <= true_rank
        proxy = 0
        for q, _, _ in basis:
            proxy |= q
        assert proxy.bit_count() <= 2 * true_rank
        largest_proxy = max(largest_proxy, proxy.bit_count())
        for q, (v, selected) in hits.items():
            combo = 0
            while v:
                mask, witness = leading[v.bit_length() - 1]
                v ^= mask
                combo ^= witness
            predicted = q
            for i, (low_form, _, rep) in enumerate(basis):
                if combo & (1 << i):
                    predicted ^= low_form
                    selected ^= rep
            assert boundaries[selected] == predicted and predicted & ~proxy == q & ~proxy
            identified += 1
        directions = homogeneous_kernel(24, rows + probes)
        for q in low:
            assert all((q & w).bit_count() % 2 == 0 for w in directions) == (q in hits)
        for result in range(1 << t):
            solution = solve_gf2(list(zip(rows, signs)) + [(v, (result >> i) & 1) for i, v in enumerate(probes)])
            if solution is None:
                continue
            measurements += 1
            for q, (v, rep) in hits.items():
                assert ((solution & q).bit_count() % 2) == (phases[rep] ^ ((solution & v).bit_count() % 2))
                conditional_values += 1
    assert largest_support >= 17 and largest_proxy <= 8 and identified > 300
    return measurements, identified, conditional_values, largest_support, largest_proxy


if __name__ == "__main__":
    print("Attainable dense observations, exposed forms, conditional values, max span/proxy widths",
          character_queries())
