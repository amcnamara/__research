"""Aligned gas budgets, competing majority masses, seam factors and complete native draws."""

from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from aligned_record_pins_on_dense_laps import AlignedRecordGas, AlignedRecordLaps, BOOSTED_RATE, BOOSTED_WIDTH
from check_affine_xor_path_evidence import direct_loss
from check_four_phase_threshold_counts import decode
from check_walls_on_three_frustrated_triangle_laps import layout
from dense_lap_partition_count import seam_average
from four_phase_native_triangle_laps import FourPhaseLaps, LABEL_RATE, SUPPORT_RATE, VACANCY_WIDTH
from four_phase_threshold_counts import phase_counts, sample_sector


def envelope_controls():
    assert 7*BOOSTED_RATE < F(1, 8) and 36*BOOSTED_RATE < 1
    assert (1 << 77)*VACANCY_WIDTH+BOOSTED_WIDTH < F(3, 5)
    assert 4**4*(8*LABEL_RATE)*(1+SUPPORT_RATE)**3 < 1
    assert 4**16*(8*LABEL_RATE)**3*(1+SUPPORT_RATE)**13 < 1


def majority_controls(model):
    """At four names every strict chart has at most one nonbaseline label."""
    law = model.law
    opened = phase_counts(law, 'open', model.records)
    printed = phase_counts(law, 'printed', model.records)
    scale = 8*law.integer_scale
    checked = 0
    for p in range(4):
        gas = AlignedRecordGas(law, p, model.records)
        prefactor = F(1, 1 << model.k) if gas.rival else F(1)
        open_mass = printed_mass = F(0)
        sites_and_labels = [((), ())]
        for v in range(law.n):
            sites_and_labels.extend([((v,), (a,)) for a in gas.options[v]])
        for sites, decoration in sites_and_labels:
            labels = [8*p]*law.n
            for v, a in zip(sites, decoration):
                labels[v] = a
            b, h = law.packed(labels)
            if not model.matches(b):
                continue
            value = prefactor*gas.decoration_weight(sites, decoration)
            assert value == law.weight(b, h, 'open')
            joins = sum(law.weight(b, h ^ sum(bit << (j*law.n) for j, bit in enumerate(flags)),
                                   'printed') for flags in product(range(2), repeat=3))
            assert joins == 8*value*seam_average(law, labels)
            open_mass += value
            printed_mass += joins/8
            checked += 1
        assert scale*open_mass == opened[p] and scale*printed_mass == printed[p]
        if gas.rival:
            assert bool(open_mass) == (2*model.k < law.n)
    rival = sum(F(opened[p], scale) for p in range(4) if p != model.phase)
    assert rival <= model.rival_envelope
    assert 0 < F(printed[None], scale) <= F(opened[None], scale) <= law.residual_envelope
    assert model.direct_partition() == law.unit*F(sum(printed.values()), law.integer_scale)
    return checked


def native_control(model, b, h, rng, *, score):
    law = model.law
    assert model.matches(b)
    word = law.complete(b, h, rng)
    helper_loss = zero = rebuilt_b = rebuilt_h = 0
    for i, transfer in enumerate(law.literal.transfers):
        packet = transfer.packet
        a, c = packet.edge
        rebuilt_b |= (word[a] ^ word[c]) << i
        rebuilt_h |= word[packet.left] << i
        hits = word[packet.left] == word[packet.right] == 0
        zero += hits
        helper_loss += hits and word[packet.helpers[0]] == 0
    assert (rebuilt_b, rebuilt_h) == (b, h)
    conditional = law.t**helper_loss / ((1 << (2*law.length+1-zero))*(1+law.t)**zero)
    expected = law.t**direct_loss(law.literal.clauses, word)
    assert law.unit*law.weight(b, h, 'printed')*conditional == expected
    if score:
        lo, hi = model.atom_interval(word, F(1, 4))
        exact = expected/model.direct_partition()
        assert 0 < lo <= exact <= hi <= F(5, 4)*lo
    return len(law.literal.clauses)


def main():
    envelope_controls()
    rng = Random(195781)
    law = FourPhaseLaps(layout(4, 73))
    checks = comparisons = printed_rows = draws = 0
    for k in (1, 2, 3, 4):
        for sites in combinations(range(4), k):
            for phase in range(4):
                model = AlignedRecordLaps(law, dict.fromkeys(sites, phase))
                checks += majority_controls(model)
                comparisons += 8
    # Hit each competing sector explicitly even though a cold random experiment rarely sees it.
    for phase in range(4):
        model = AlignedRecordLaps(law, {law.order[0]//3: phase})
        for sector in (None, 0, 1, 2, 3):
            b, h = sample_sector(law, sector, rng, 'printed', model.records)
            assert decode(law, b, h)[1] == sector
            printed_rows += native_control(model, b, h, rng, score=True)
            draws += 1
        retained = model.prepare_retained_sampler()
        for _ in range(2):
            printed_rows += native_control(model, *retained(rng), rng, score=True)
            draws += 1
        full = model.prepare_sampler()(rng)
        lo, hi = model.atom_interval(full, F(1, 4))
        assert lo == hi == law.t**direct_loss(law.literal.clauses, full)/model.direct_partition()
        printed_rows += len(law.literal.clauses)
        draws += 1
        violated = law.complete(*law.packed([8*((phase+1) % 4)]*4), rng)
        assert model.atom_interval(violated, F(1, 4)) == (0, 0)

    law8 = FourPhaseLaps(layout(8, 869))
    pins = {law8.order[i]//3: 0 for i in (0, 1)}
    assert len(pins) == 2
    model = AlignedRecordLaps(law8, pins)
    exact = model.direct_partition()
    coarse = model.partition_interval(F(1, 4))
    fine = model.partition_interval(F(1, 1 << 35))
    assert 0 < coarse[0] <= exact <= coarse[1] <= F(5, 4)*coarse[0] and coarse[0] != coarse[1]
    assert fine == (exact, exact)
    for n in (8, 12):
        law = FourPhaseLaps(layout(n, 217+n))
        model = AlignedRecordLaps(law, {law.order[i]//3: 0 for i in range(n//4)})
        retained = model.prepare_chart_sampler()
        for _ in range(3):
            printed_rows += native_control(model, *retained(rng), rng, score=False)
            draws += 1
        # Dense nonzero evidence also exercises the direct printed private-bit trace.
        full_pins = AlignedRecordLaps(law, dict.fromkeys(range(n-1), 3))
        retained = full_pins.prepare_retained_sampler()
        printed_rows += native_control(full_pins, *retained(rng), rng, score=True)
        draws += 1
    print('strict chart label comparisons', checks, 'pinned open/printed chart masses', comparisons,
          'exact and approximate count checks', 2, 'full native draws', draws, 'printed rows', printed_rows)


if __name__ == '__main__':
    main()
