"""Uniform permutation probabilities and fixed-order scattered-buffer transfer checks."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, isqrt, prod
from random import Random

from interior_selector_marginal import bridge, mul, power, private, trace_chain
from sampler_local_views import mgg_edges
from signed_expander_passive_escape import matrix_product
from supplied_cycle_role_order import all_roles, supplied_layout
from uniform_cycle_shuffle import cycle_certificate, independent_donors, patch_probability, successful_tests


def uniform_counts():
    total = 0
    for size, t, d, copies, width in ((7, 1, 2, 2, 1), (8, 2, 5, 1, 1),
                                      (8, 2, 3, 2, 1), (8, 1, 5, 1, 2)):
        donors = {t+i: i//copies for i in range(d*copies)}
        good = sum(bool(successful_tests(row, [tuple(range(t))], donors, width))
                   for row in permutations(range(size)))
        assert F(good, factorial(size)) == patch_probability(size, t, d, copies, width)
        total += factorial(size)
    return total


def permutation_changes():
    size, copies, width = 7, 2, 1
    tests, donors = [(0,), (1,), (2,)], {j: (j-3)//copies for j in range(3, 7)}
    counts, prefixes = {}, defaultdict(lambda: [0, 0])
    shared, moves = 0, 0
    for row in permutations(range(size)):
        good = successful_tests(row, tests, donors, width)
        chosen = independent_donors(good)
        assert sum(len(good[i]) for i in chosen) == len(set().union(*(good[i] for i in chosen)))
        assert len(chosen)*(1+4*copies*width**2) >= len(good)
        shared += int(len(chosen) < len(good))
        counts[row] = len(good)
        for k in range(size+1):
            entry = prefixes[row[:k]]
            entry[0] += len(good)
            entry[1] += 1
    bound = 4*width+4
    for row, old in counts.items():
        for i, j in combinations(range(size), 2):
            neighbor = list(row)
            neighbor[i], neighbor[j] = neighbor[j], neighbor[i]
            assert abs(old-counts[tuple(neighbor)]) <= bound
            moves += 1
    for prefix in prefixes:
        rest = set(range(size))-set(prefix)
        if rest:
            children = [F(*prefixes[prefix+(i,)]) for i in rest]
            assert max(children)-min(children) <= bound
    mean = F(sum(counts.values()), len(counts))
    assert mean == 3*patch_probability(7, 1, 2, 2, 1) and shared > 0
    return moves, len(prefixes), shared


def scattered_traces():
    checked = 0
    for spacer in (1, 2, 4):
        letters = [mul(private(c), bridge(spacer)) for c in range(2)]
        probe = mul(private(1, probe=True), bridge(spacer, 1))
        for width in (1, 2, 4):
            run = power(letters[1], width)
            left = [run[i][0] for i in range(3)]
            right = [F(v, run[0][0]) for v in run[0]]
            proj = [[u*v for v in right] for u in left]
            ratios = [proj[i][j]/run[i][j] for i in range(3) for j in range(3)]

            def form(matrix):
                return sum(right[i]*matrix[i][j]*left[j] for i in range(3) for j in range(3))

            for external in (([], [0, 1], [1]), ([1, 0], [], [0, 0]), ([1], [0], [1, 0, 0])):
                ext = [matrix_product(letters[c] for c in segment) for segment in external]
                ext[-1] = mul(ext[-1], probe)
                outside = prod(form(mat) for mat in ext)
                for controls in product(range(2), repeat=3):
                    raw, replaced = [], []
                    for truth, matrix in zip(controls, ext):
                        raw.extend((run, letters[truth], run, matrix))
                        replaced.extend((proj, letters[truth], proj, matrix))
                    actual, projected = trace_chain(raw), trace_chain(replaced)
                    assert projected == outside*prod(form(letters[c]) for c in controls)
                    assert min(ratios)**6 * actual <= projected <= max(ratios)**6 * actual
                    checked += 1
    return checked


def complete_order():
    n = 4096
    slots = dict(zip(all_roles(n), range(3*n)))
    triples, _, patches, _, template = supplied_layout(n, slots, 1, 1, 0, 1)
    assert triples
    # Independently isolate the first triple in a full original label list,
    # with an unrelated body edge between every two focal windows.
    region = patches[0][1] | patches[1][1]
    all_sites = set().union(*(sites for _, sites in patches))
    edges = mgg_edges(isqrt(3*n-1)+1)
    focal, donor, rest = [], [], []
    for label in template[:-1]:
        kind = label[0]
        if kind == "gate":
            hosts = (slots[label[:3]],)
        elif kind == "eq":
            hosts = edges[label[1]]
        elif kind == "reward":
            hosts = (label[1],)
        else:
            hosts = (slots[label[:2]],)
        if any(v in region for v in hosts):
            focal.append(label)
        elif kind == "pin" and label[1] >= n//2 and hosts[0] not in all_sites:
            donor.append(label)
        else:
            rest.append(label)
    rng = Random(918)
    for labels in (focal, donor, rest):
        rng.shuffle(labels)
    body = []
    for label in focal:
        body.extend((donor.pop(), label, donor.pop(), rest.pop()))
    body.extend(donor+rest+[("probe",)])
    order, kept, successful, counts, pool = cycle_certificate(n, slots, 1, 1, body, radius=0, width=1)
    assert order == body and triples[0] in kept and successful and sum(counts) >= len(focal)
    assert pool >= n//4 and set(order) == set(template)
    random_order, retained, _, _, _ = cycle_certificate(n, slots, 1, 1, rng=Random(11), radius=0, width=1)
    assert set(random_order) == set(template) and random_order[-1] == ("probe",)
    return len(template), len(focal), len(retained)


if __name__ == "__main__":
    moves, prefixes, overlaps = permutation_changes()
    print(f"Checked {uniform_counts():,} complete permutations, {moves:,} transpositions, "
          f"{prefixes:,} martingale prefixes and {overlaps:,} donor-conflict cases.")
    labels, focal, typical = complete_order()
    print(f"Verified {scattered_traces()} fixed-order transfer identities. A {labels:,}-label "
          f"order passed the certificate with {focal} scattered focal letters in one test. "
          f"The seeded ordinary shuffle retained {typical} tests at this finite size.")
