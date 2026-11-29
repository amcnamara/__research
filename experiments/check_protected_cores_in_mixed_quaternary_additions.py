"""Audit protected cores against direct syndrome counts, row lifts and stochastic edges."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from random import Random

from check_irregular_quaternary_quotients import cubic_expansion
from check_root_support_on_mixed_quaternary_additions import permutation_matrix
from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from protected_cores_in_mixed_quaternary_additions import (
    ProtectedCrossedRootLaw, core_size, is_crossed_mixture,
)
from root_support_on_mixed_quaternary_additions import DIGITS, quotient, suppress_regions
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw
from subdividing_closed_quaternary_registers import SubdividedRegisters


def mixtures():
    frames = tuple(permutations(DIGITS))
    cross = [p for p in frames if p[0] % 2 != p[2] % 2]
    for p in frames:
        assert is_crossed_mixture(permutation_matrix(p)) == (p in cross)
    rng = Random(88120)
    controls = Counter()
    # Two half-weight permutations are a 2-regular bipartite multigraph.
    # A decomposition into crossed permutations exists iff each used edge is
    # attainable jointly in a half-integral or general convex solution. For
    # these pairs, enumerate all cycle toggles and check the complementary pair.
    for p, q in combinations(frames, 2):
        matrix = tuple(tuple(F((p[a] == b)+(q[a] == b), 2) for b in DIGITS) for a in DIGITS)
        possible = [f for f in cross if all(matrix[a][b] for a, b in enumerate(f))]
        expected = any(all(2*matrix[a][b] == (f[a] == b)+(g[a] == b)
                           for a, b in product(DIGITS, repeat=2))
                       for f, g in product(possible, repeat=2))
        assert is_crossed_mixture(matrix) == expected
        controls["midpoints"] += 1
    for _ in range(128):
        samples = rng.choices(cross, k=13)
        matrix = tuple(tuple(F(sum(p[a] == b for p in samples), 13)
                             for b in DIGITS) for a in DIGITS)
        assert is_crossed_mixture(matrix)
        controls["positive mixtures"] += 1
    return dict(controls)


def all_charges():
    rng = Random(11291)
    clique = list(combinations(range(4), 2))
    cases = []
    for extension in ([], [(0,4)], [(0,4),(2,4)], [(0,4),(4,5),(3,5)]):
        edges = clique+extension
        n = max(max(e) for e in edges)+1
        syndromes = Counter({(0,)*n: 1})
        for i, (v, w) in enumerate(edges):
            frame = list(DIGITS)
            if i < len(clique):
                frame[1], frame[2] = frame[2], frame[1]
            if rng.randrange(2):
                frame.reverse()
            new = Counter()
            for record, count in syndromes.items():
                for d in DIGITS:
                    row = list(record)
                    row[v] = (row[v]+d) % 4
                    row[w] = (row[w]+frame[d]) % 4
                    new[tuple(row)] += count
            syndromes = new
        assert len(syndromes) == 4**n
        # On this cubic K4 the exact all-shifts maximal discrepancy is a
        # stronger calibration than the published coarse 3-core bound.
        scale = 4**(len(edges)-n)
        relative_error = max(abs(F(c, scale)-1) for c in syndromes.values())
        assert relative_error**7 <= F(107,128)**4
        cases.append((len(syndromes), relative_error))
    return cases


def physical_rows():
    rng = Random(129012)
    results = []
    for size in (4, 24):
        base = list(combinations(range(4), 2)) if size == 4 else cycle_matching(size)
        law = ClosedQuaternaryLaw(make_rows(base, set(range(len(base))), rng, general=True))
        new = SubdividedRegisters(law, 2 if size == 4 else 1)
        shuffled = list(new.rows)
        rng.shuffle(shuffled)
        sampler = ProtectedCrossedRootLaw(shuffled, names=new.names)
        q = quotient(sampler.law)
        assert core_size(*q) == 0
        assert core_size(*suppress_regions(*q)) == size == sampler.core
        if size == 4:
            old = law.forest_count()
            assert abs(F(old, 1 << size)-1)**7 <= sampler.error_seventh_power
            assert sampler.law.component_elimination().count() == old*new.fiber_size
        word = sampler.draw(rng)
        assert not loss(literal_masks(shuffled), word)
        assert not loss(literal_masks(law.rows), new.project(word))
        results.append((size, sampler.law.n, len(shuffled)))
    # The original bound charged each vertex of this long exterior cycle.
    # A complete crossed K4 remains protected at its attachment.
    n = 48
    network = list(combinations(range(4),2))+[(0,4),(0,n+3)]
    network += [(v,v+1) for v in range(4,n+3)]
    edges, cross = cubic_expansion(network)
    sampler = ProtectedCrossedRootLaw(make_rows(edges, cross, rng, general=True))
    assert sampler.core == 4 and all(x >= 1 for _, x in sampler.law.error_bounds)
    assert not loss(literal_masks(sampler.law.rows), sampler.draw(rng))
    results.append((4, sampler.law.n, len(sampler.law.rows)))
    return results


if __name__ == "__main__":
    print("crossed mixtures and two-permutation controls", mixtures(), flush=True)
    print("complete syndrome tables and maximal errors with attachments", all_charges(), flush=True)
    print("protected cores, original cubic packet counts and scored clauses", physical_rows(), flush=True)
