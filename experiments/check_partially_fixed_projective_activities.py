"""Check erasure injectivity, signed ring cancellation, physical distances and preserved edge weights."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from average_and_pointwise_projective_support import (
    affine_core_count, compiled_flow_core, flow_source, matching_residue, registered_moduli, registered_prime,
)
from check_average_and_pointwise_projective_support import fixed_host_words, flows, support_of
from check_input_pivots_for_projective_witness_tensors import scramble
from counting_witnesses_from_prime_field_scores import padding_score
from partially_fixed_projective_activities import (
    ProtectedFlowFamily, affine_partial_live, code_masks, equality_ring, evaluation_masks,
    predict_from_coordinate_pins, predict_from_small_restrictions,
)
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def all_affine_spaces(d):
    spaces = {frozenset((0,))}
    for v in range(1, 1 << d):
        spaces |= {s | {x ^ v for x in s} for s in spaces}
    return {tuple(sorted(x ^ t for x in s)) for s in spaces for t in range(1 << d)}


def residual(words, mask, points, p):
    sites = [i for i in range(mask.bit_length()) if mask >> i & 1]
    values = Counter()
    feasible = False
    for x in words:
        contribution = prod(pair[x >> i & 1] for i, pair in zip(sites, points)) % p
        feasible |= bool(contribution)
        values[x & ~mask] += contribution
    return feasible, any(v % p for v in values.values())


def exhaustive_erasures():
    spaces = all_affine_spaces(3)
    checks = bad_sets = 0
    for p in (3, 5):
        points = [(1, t) for t in range(p)]+[(0, 1)]
        for words in spaces:
            for mask in range(8):
                injective = len({x & ~mask for x in words}) == len(words)
                found = False
                for fixed in product(points, repeat=mask.bit_count()):
                    feasible, live = residual(words, mask, fixed, p)
                    assert feasible or not live
                    found |= feasible and not live
                    checks += 1
                assert found == (not injective)
                if found:
                    h = next(x ^ words[0] for x in words if x != words[0] and not (x ^ words[0]) & ~mask)
                    j = (h & -h).bit_length()-1
                    signs = [(1, p-1 if i == j else 1) for i in range(3) if mask >> i & 1]
                    assert residual(words, mask, signs, p) == (True, False)
                    bad_sets += 1
    return len(spaces), checks, bad_sets


def toy_signed_print(rng):
    core = list(equality_ring(2, 5, 1))
    n = 6
    total = (n+16)**3
    prime = registered_prime(n)
    formula = ternary_padded_formula(core, n, total, 1)
    names = list(range(1, total+1))
    signed, labels, _, signs = scramble(formula, names, {v: (1, 1) for v in names}, rng)
    tail = [(1, t) if t < prime else (0, 1) for t in (rng.randrange(prime+1) for _ in range(total-n))]
    assert padding_score(prime, tail)
    inverse = pow(2, -1, prime)
    receipts = []
    for sign in (1, -1):
        head = [(1, 1)]*n
        head[1], head[2] = (1, 2), (1, sign*inverse % prime)
        assert all(t not in (0, 1, prime-1) and (t*t+1) % prime for t in (head[1][1], head[2][1]))
        canonical = head+tail
        received = {}
        for v, pair in zip(names, canonical):
            a, b = pair[::signs[v]]
            received[labels[v]] = (1, b*pow(a, -1, prime) % prime) if a else (0, 1)
        predicted = predict_from_coordinate_pins(signed, received, prime)
        truth = bool(sum(prod(pair[b] for pair in head) for b in (0, 1)) % prime)
        assert predicted and (truth == (sign == 1))
        assert predict_from_small_restrictions(signed, received, prime, n) == truth
        assert predict_from_small_restrictions(signed, received, prime, n-1)
        receipts.append((predicted, truth))
    # With five sites fixed the remaining projective line loses exactly its one zero.
    held = [(1, 1), (1, 2), (1, -inverse % prime), (1, 1), (1, 1)]
    line = [(1, t) for t in range(prime)]+[(0, 1)]
    assert sum(bool(sum(prod(pair[b] for pair in held+[u]) for b in (0, 1)) % prime) for u in line) == prime
    return total, prime, receipts


def explicit_partial_checks():
    rows = [tuple(-i if mask >> (i-1) & 1 else i for i in (1, 2, 3))
            for mask in range(8) if mask.bit_count() % 2]
    live = (0, 3, 5, 6)
    checks = 0
    for mask in range(8):
        subset = [i for i in range(3) if mask >> i & 1]
        for fixed in product(((1, 0), (1, 1), (1, 2), (0, 1)), repeat=len(subset)):
            u = [(1, 1)]*3
            for i, point in zip(subset, fixed):
                u[i] = point
            assert affine_partial_live(rows, (1, 2, 3), u, 3, subset) == residual(live, mask, fixed, 3)[1]
            checks += 1
    return checks


def fixed_site_inflation():
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    words = flows(4, edges, [1]*4)
    receipts = []
    for extra in (0, 5):
        source, sites = flow_source(4, edges, [1]*4, extra)
        core, size, _, _ = compiled_flow_core(4, edges, [1]*4, extra)
        used = [abs(v) for row in source for v in row]
        used_names = set(used)
        copies = used+[v for v in range(1, sites+1) if v not in used_names]
        lifted = [sum(1 << j for j, v in enumerate(copies) if word >> (v-1) & 1) for word in words]
        assert len(lifted) == 2 and all(accepted(core, w, size) for w in lifted)
        active = lifted[0] ^ lifted[1]
        assert active.bit_count() == 32
        if extra:
            assert active.bit_count()**2 <= size
        receipts.append((size, active.bit_count(), registered_prime(size)))
    return receipts


def masks_test():
    receipts = []
    for dim, bits in ((3, 3), (6, 4), (12, 4)):
        counts = evaluation_masks(dim, bits)
        q = 1 << bits
        assert sum(counts.values()) <= q*(q-1)
        minimum = min(sum(n for mask, n in counts.items() if (mask & x).bit_count() % 2)
                      for x in range(1, 1 << dim))
        assert 2*minimum >= (q-dim+1)*q
        receipts.append((dim, q, sum(counts.values()), minimum))
    # Exercise the automatic polynomial evaluation branch without enumerating its message cube.
    counts = code_masks(20, Fraction(1, 4))
    assert sum(counts.values()) <= 128*127 and len(counts) < 2**20-1
    return receipts


def accepted(rows, word, size):
    packed = word.to_bytes((size+7)//8, "little")
    def bit(v):
        return packed[(v-1)//8] >> ((v-1) % 8) & 1
    return all(any(bit(abs(v)) == int(v > 0) for v in row) for row in rows)


def printed_family_tests():
    reports = []
    for side in (2, 3):
        tolerance = Fraction(1, 4)
        family = ProtectedFlowFamily(side, tolerance)
        edge_words = fixed_host_words(side)
        cores = []
        for extra in (0, 2):
            rows, n, join, reps = family.print_core(extra)
            assert n == family.base_size+(family.repeat+extra)*family.stride
            degree = Counter(abs(v) for row in rows for v in row)
            assert len(degree) == n and max(degree.values()) <= 8 and degree[join] < 8
            assert all(len(row) == len(set(map(abs, row))) == 3 for row in rows)
            physical = [family.lift(w, extra) for w in edge_words]
            assert all(accepted(rows, w, n) for w in physical)
            distance = min((a ^ b).bit_count() for a, b in combinations(physical, 2))
            assert Fraction(distance, n) > Fraction(1, 2)-tolerance
            projections = [sum(((word >> (v-1)) & 1) << i for i, v in enumerate(reps)) for word in physical]
            assert projections == edge_words
            disabled = [0, side+1]
            residue = matching_residue(family.vertices, family.edge_count, 37, support_of(projections, 37), disabled)
            assert residue == (1 if side == 2 else 3)
            if not extra and side == 2:
                assert affine_core_count(rows, range(1, n+1), 0)[0] == len(edge_words)
            cores.append((n, distance, registered_prime(n)))
        initial = cores[0][0]
        moduli = list(registered_moduli(initial, family.edge_count, family.stride))
        assert prod(p for _, p in moduli) > 1 << family.edge_count
        assert all(registered_prime(initial+extra*family.stride) == p for extra, p in moduli)
        reports.append((side, family.base_size, family.repeat, family.stride, cores))
    return reports


if __name__ == "__main__":
    print("affine spaces, projective restrictions and failing mask/field pairs:", exhaustive_erasures())
    print("signed registered plus/minus controls:", toy_signed_print(Random(7405)))
    print("literal partial-fiber checks, fixed-site inflation:", explicit_partial_checks(), fixed_site_inflation())
    print("polynomial evaluation panels (dimension, field, sites, minimum distance):", masks_test())
    print("physical core distances and registered primes:", printed_family_tests())
