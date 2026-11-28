"""Enumerate rare-word envelopes and compare corrected draws and intervals with original physical atoms."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from passive_packet_perfect_sample import weighted_index
from physical_cycles_with_dominant_rails import PhysicalRails, RailEnvelope
from sampling_bounded_opposition_cycles import OppositionCycles
from xor_output_parity_path import ParityPath, ParityStage


def finite(rng):
    atoms = bins = intervals = draws = 0
    for n in (1, 4, 8):
        h = ((1 << n)-1)//3
        roots = [F(1+(i % 2), 4+i) for i in range(n)]
        words = tuple(range(1 << n))
        weights = {}
        for w in words:
            defects = w ^ h
            individual = prod(roots[i]**2 for i in range(n) if defects >> i & 1)
            neighbor_pairs = (defects & (defects >> 1)).bit_count()
            weights[w] = 133*individual/F(2**neighbor_pairs)
        for pins in ({}, {0: 1}, {i: i % 2 for i in range(n)}):
            law = RailEnvelope(h, roots, pins)
            labels = [w for w in words if all((w >> i) & 1 == b for i, b in pins.items())]
            target = sum(weights[w] for w in labels)
            def root_weight(w):
                return prod(r for bit, r in law.free if (w ^ law.anchor) & bit)
            for eps in (F(1), F(1, 7), F(1, 1 << 18)):
                threshold = eps/(4*law.root_mass)
                heavy = set(law.heavy_labels(threshold))
                direct = {w for w in labels if root_weight(w) >= threshold}
                assert heavy == direct and len(heavy) <= law.root_mass/threshold
                tail = sum(weights[w] for w in labels if w not in heavy)
                assert tail <= eps*weights[law.anchor]/4
                lo, hi = law.count_interval(eps, lambda w, e: (weights[w]/(1+e), weights[w]))
                assert lo <= target <= hi <= (1+eps)*lo
                intervals += 1
                bins += len(labels)
            for w in labels:
                d = root_weight(w)**2
                assert weights[w] <= d*weights[law.anchor]
                prob = d/law.mass
                acceptance = weights[w]/(4*d*weights[law.anchor])
                assert prob*acceptance == weights[w]/(4*law.mass*weights[law.anchor])
                atoms += 1
            def selector(choices):
                values = [weights[w]*c for w, c in choices]
                return lambda source: choices[weighted_index(values, source)][0]
            sample = law.prepare_label_sampler(selector)
            for _ in range(42):
                assert sample(rng) in labels
                draws += 1
    # At large q the square-root mass constant makes enumeration independent of 2^q.
    n = 128
    law = RailEnvelope(0, [F(1, 8*n)]*n)
    assert 1 < law.root_mass < F(8, 7)
    large = []
    for eps in (F(1, 4), F(1, 512), F(1, 1 << 22)):
        labels = list(law.heavy_labels(eps/(4*law.root_mass)))
        large.append(len(labels))
        assert len(labels) <= 4*law.root_mass**2/eps
    return atoms, bins, intervals, draws, large


def physical(rng):
    body, rows = physical_fixture()
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    weights = literal_masses(body, rows)
    first = ((0, 1), (2, 3))
    cases = checks = draws = 0
    for last in (first, ((0, 3), (1, 2))):
        path = OppositionCycles(raw, first, last, cutoff=0)
        n = len(path.generators)
        masses = [weights[path.raw_word(w)] for w in range(1 << n)]
        preferred = max(range(1 << n), key=masses.__getitem__)
        ratios = [max(F(masses[w ^ (1 << j)], masses[w]) for w in range(1 << n) if (w ^ preferred) & (1 << j) == 0)
                  for j in range(n)]
        if max(ratios) > 1:
            continue
        roots = [(1+r)/2 for r in ratios]
        for pins in ({}, {2: 1}):
            rail = PhysicalRails(path, preferred, roots, pins)
            eligible = [w for w in range(1 << n) if all(path.raw_word(w) >> j & 1 == b for j, b in pins.items())]
            total = sum(masses[w] for w in eligible)
            for eps in (F(1, 8), F(1, 4)):
                lo, hi = rail.count_interval(eps)
                assert lo <= total <= hi <= (1+eps)*lo
                checks += 1
            sample = rail.prepare_sampler()
            for _ in range(2):
                bits, colors = sample(rng)
                parents = tuple(bits[v] for v in body.parent_ids)
                tau = tuple(bits[v] for v in body.selector_ids)
                work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
                physical_word = sum((work[2*i][0] ^ work[2*i+1][0]) << i for i in range(4))
                assert path.coordinates(physical_word) in eligible
                assert path.fixed(physical_word).atom_weight(parents, (tau, work, colors)) == literal_weight(
                    rows, raw.stage.base, bits, colors)
                draws += 1
            cases += 1
    assert cases >= 2
    return cases, checks, draws


if __name__ == "__main__":
    print("accepted atoms, tail bins, enclosures, draws and retained large-cube words", finite(Random(87274)), flush=True)
    print("physical fibers, literal partition enclosures and complete atoms", physical(Random(20284)), flush=True)
