"""Check disjoint complementary domains, unequal pole masses, severe parity pins and full physical atoms."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_affine_physical_xor_path import literal_weight
from check_fractional_matching_orientations import literal_masses, physical_fixture
from passive_packet_perfect_sample import weighted_index
from sampling_bounded_opposition_cycles import OppositionCycles
from two_nearest_physical_cycle_centers import NearestCycleCenters, TwoCenterPhysicalPath
from xor_output_parity_path import ParityPath, ParityStage


def domains(rng):
    tables = atoms = draws = 0
    n = 5
    reference, full = 5, (1 << n)-1
    roots = tuple(F(1, 4+j) for j in range(n))
    basic = NearestCycleCenters(reference, roots)
    weights = {}
    for w in range(1 << n):
        p = basic.owner(w)
        d = w ^ p
        envelope = prod(r*r for j, r in enumerate(roots) if d >> j & 1)
        # Some two-error words outweigh their immediate one-error predecessors.
        weights[w] = F(envelope)*(1 if p == reference else 2**60)/(1+(1535 if d.bit_count()==1 else 0))
    assert weights[reference ^ 3] > weights[reference ^ 1]
    for labels in product((None, 0, 1), repeat=n):
        pins = {j: v for j, v in enumerate(labels) if v is not None}
        law = NearestCycleCenters(reference, roots, pins)
        permitted = [w for w in weights if all((w >> j & 1) == b for j, b in pins.items())]
        total = sum(weights[w] for w in permitted)
        envelope_total = sum(weights[p]*chart.mass*law.forced[p] for p, chart in law.charts.items())
        for w in permitted:
            p = law.owner(w)
            assert p in law.charts
            chart = law.charts[p]
            error = prod(r*r for v,r in chart.free if (w ^ chart.anchor) & v)
            bound = error*law.forced[p]
            proposed = weights[p]*chart.mass*law.forced[p]/envelope_total * error/chart.mass
            accept = weights[w]/(4*weights[p]*bound)
            assert 0 < accept <= F(1,4) and proposed*accept == weights[w]/(4*envelope_total)
            atoms += 1
        for eps in (F(1), F(1, 10), F(1, 1 << 70)):
            lo, hi = law.count_interval(eps, lambda w, e: (weights[w]/(1+e), weights[w]))
            assert lo <= total <= hi <= (1+eps)*lo
            tables += 1
    def selector(choices):
        masses = [weights[w]*c for w,c in choices]
        return lambda source: choices[weighted_index(masses, source)][0]
    for cut in ({}, {0: (reference ^ full) & 1}, {i: reference >> i & 1 for i in range(n)}):
        law = NearestCycleCenters(reference, roots, cut)
        sample = law.prepare_label_sampler(selector)
        for _ in range(25):
            w = sample(rng)
            assert all(w >> j & 1 == z for j,z in cut.items())
            draws += 1
    return atoms, tables, draws


def physical(rng):
    body, rows = physical_fixture()
    raw = ParityPath(body, ParityStage(body.stage, {}, 2))
    first = ((0,1), (2,3))
    path = OppositionCycles(raw, first, first, cutoff=0)
    literal = literal_masses(body, rows)
    masses = [literal[path.raw_word(w)] for w in range(4)]
    reference = max(range(4), key=masses.__getitem__)
    other = reference ^ 3
    ratio = max(F(masses[w],masses[reference]) for w in range(4) if w not in (reference,other))
    roots = [(1+ratio)/2]*2
    counts = draws = 0
    for pins in ({}, {0:0}, {0:1}, {0:0,2:1}, {0:1,2:0}):
        law = TwoCenterPhysicalPath(path,reference,roots,pins)
        eligible = [w for w in range(4) if all(path.raw_word(w) >> j & 1 == v for j,v in pins.items())]
        total = sum(masses[w] for w in eligible)
        for eps in (F(1,8), F(1,16)):
            lo, hi = law.count_interval(eps)
            assert lo <= total <= hi <= (1+eps)*lo
            counts += 1
        sample = law.prepare_sampler()
        for _ in range(2):
            bits, colors = sample(rng)
            h = tuple(bits[v] for v in body.parent_ids)
            tau = tuple(bits[v] for v in body.selector_ids)
            work = tuple(tuple(bits[v] for v in ids) for ids in body.work_ids)
            w = sum((work[2*i][0]^work[2*i+1][0]) << i for i in range(4))
            assert path.coordinates(w) in eligible
            assert path.fixed(w).atom_weight(h,(tau,work,colors)) == literal_weight(rows,raw.stage.base,bits,colors)
            draws += 1
    return counts, draws


if __name__ == "__main__":
    print("accepted word formulas, certified pinned intervals and complement draws",domains(Random(8894)),flush=True)
    print("literal physical mass enclosures and complete microscopic draws",physical(Random(95982)),flush=True)
