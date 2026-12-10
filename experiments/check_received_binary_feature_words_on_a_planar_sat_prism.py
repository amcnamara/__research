"""Verify binary-component counts and full words on the same numbered prism as the ternary cover reduction."""

from fractions import Fraction
from itertools import chain, product
from random import Random

import networkx as nx

from binary_features_in_the_measured_planar_sat_reference import BinaryFeatureReference, signed_components
from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_extensive_scrambled_parities_on_a_cubic_planar_grid_ring import dense_basis
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from local_measurement_ranks_on_numbered_cyclic_sat_sources import LocallyMeasuredReference
from marked_energy_histograms_on_buffered_sat_spins import sector_histograms
from measuring_supported_affine_codes_on_planar_sat_ornaments import compile_matching, physical_spin_check
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from pricing_observed_planar_sat_frames_at_the_native_verifier import ObservedFramePrices


def expect_error(call, fragment):
    try:
        call()
    except ValueError as error:
        assert fragment in str(error), str(error)
    else:
        raise AssertionError(fragment)


def affine_controls():
    rng = Random(874121)
    counts = [0, 0, 0]
    for n in range(2, 7):
        for _ in range(220):
            rank = rng.randrange(1, n+2)
            columns = [rng.getrandbits(rank) for _ in range(n)]
            target = rng.getrandbits(rank)
            words = set()
            for y in range(1 << n):
                syndrome = 0
                for j, column in enumerate(columns):
                    if y >> j & 1:
                        syndrome ^= column
                if syndrome == target:
                    words.add(y)
            if not words:
                expect_error(lambda: signed_components(columns, target), "inconsistent")
                counts[0] += 1
                continue
            # Independent verifier: intersect every true unary/binary affine projection.
            patterns = [s for s in range(1, 1 << n) if s.bit_count() <= 2]
            requirements = [(s, next(iter(bits))) for s in patterns
                            if len(bits := {(s&y).bit_count()%2 for y in words}) == 1]
            closure = {y for y in range(1 << n) if all((s&y).bit_count()%2 == b for s,b in requirements)}
            if closure != words:
                expect_error(lambda: signed_components(columns, target), "arity at least three")
                counts[1] += 1
                continue
            groups = signed_components(columns, target)
            generated = {sum((offset ^ bit) << j for (_, entries), bit in zip(groups, bits, strict=True)
                             for j, offset in entries)
                         for bits in product(*[(0,1) if free else (0,) for free,_ in groups])}
            assert generated == words
            counts[2] += 1
    print("checked affine spaces: inconsistent, nonbinary, exactly binary", counts)


def scrambled(observations, seed):
    names = sorted(set(chain.from_iterable(sites for sites,_ in observations)))
    index = {v: i for i,v in enumerate(names)}
    masks = [sum(1 << index[v] for v in sites) for sites,_ in observations]
    rows, target = dense_basis(masks, [b for _,b in observations], seed)
    return tuple((tuple(v for i,v in enumerate(names) if row >> i & 1), (target >> j) & 1)
                 for j,row in enumerate(rows))


def received(decorated):
    cover = compile_matching(2, ((0,2,4),(0,2,5),(0,3,4),(1,3,5)), 6)
    graph = cover.graph
    rich, _ = triangle_rich_cubic(graph)
    case = independent_set_print(rich, decorated, repeats=1, seed=74511+decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(64571)))
    orientation = nx.bipartite.color(graph)
    by_side = [[j for j,(u,_) in enumerate(graph.edges()) if orientation[u] == s] for s in (0,1)]
    a, b, c = by_side[0][0], by_side[1][0], by_side[0][1]
    def sites(edge, pair):
        return tuple(len(graph)+12*edge+i for i in pair)
    weighted = [sites(j,(3,4)) for j in (a,b,c)]
    simple = [physical_spin_check(case, chain(*weighted[:2]), 1), physical_spin_check(case, weighted[2], 1)]
    repeats = 2*len(rich)+31
    w = grid_weight(COLD_CELL)**repeats
    model = BinaryFeatureReference(reader, pins, simple, weight=w)
    assert model.floor == -94 and model.g == 192*3**15
    assert sorted(model.minima.shore_weights) == [48*3**15,144*3**15]
    phase_masses = []
    for weights, total in zip(model.minima.phase_weights, model.minima.shore_weights, strict=True):
        two, = [pair for pair in weights if len(pair) == 2]
        phase_masses.extend(total*i//sum(two) for i in two)
    assert sorted(phase_masses) == [i*3**15 for i in (12,36,36,108)]
    hist, width = sector_histograms(model.law, model.fiber.columns, len(model.fiber.logical))
    measured = hist[model.fiber.target]
    assert (min(measured), measured[min(measured)]) == (model.floor, model.g)
    assert sum(measured.values()) == model.fiber.logical_count
    ground_law = [Fraction(t,192) for t in (108,36,12,36)]
    assert sum(abs(p-Fraction(1,4)) for p in ground_law)/2 == Fraction(5,16)

    other = [j for j in range(len(graph.edges())) if j not in (a,b,c)]
    flat = [sites(j,(2,7)) for j in other[:3]]
    full = simple + [physical_spin_check(case, chain(weighted[0], flat[0]), 1),
                     physical_spin_check(case, chain(flat[1], flat[2]), 0)]
    lane = next(v for v in simple[0][0] if v not in pins)
    full.append(((lane,),1))
    transformed = scrambled(full, 76943) + (full[0], ((),0))
    model = BinaryFeatureReference(reader, pins, transformed, weight=w)
    incumbent = LocallyMeasuredReference(reader, pins, full, weight=w)
    assert (model.floor,model.g) == (incumbent.floor,incumbent.g)
    assert len(model.fiber.logical) == 4 and len(model.fiber.lanes) == 1
    assert model.fiber.lift_count == 1 << (29*len(rich)-1)
    assert len(model.minima.groups) == 3 and model.floor == -94
    expect_error(lambda: BinaryFeatureReference(reader,pins,full+[(full[0][0],1^full[0][1])],weight=w), "contradict")
    expect_error(lambda: BinaryFeatureReference(reader,pins,cover.physical(case),weight=w), "arity at least three")

    ground = model.ground_logical(Random(71351))
    positive = min((ground ^ (1 << i) for i,column in enumerate(model.fiber.columns) if not column
                    and model.law.energy(ground ^ (1 << i)) > model.floor), key=model.law.energy)
    class UniformArm(Random):
        def randrange(self, upper):
            if upper == model.g*model.law.q.denominator + model.fiber.logical_count*model.law.q.numerator:
                return model.g*model.law.q.denominator
            return 0
        def getrandbits(self, n):
            if n == model.law.N:
                return positive
            return super().getrandbits(n)
    assert model.logical_draw(UniformArm(127)) == positive
    reads = [model.draw(Random(17501)), model.fiber.lift(positive,Random(71387))]
    prices = ObservedFramePrices.received(reader)
    words, costs = [], []
    for named in reads:
        cost, word = reader.native.complete(named)
        assert literal_loss(case.native.printed,word,set(word)) == cost
        assert all(word[v] == bit for v,bit in pins.items())
        assert all(sum(word[v] for v in group)%2 == bit for group,bit in full+list(transformed))
        a,b,c = prices.prices(named).actual
        words.append(word)
        costs.append(repeats*(a+b)+c)
    p,_,rows,actual = checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words)
    assert actual == tuple(costs) and p == 389310
    print("layout, exact two-phase count, histogram levels/width, mixed rank/lane rank, two shore masses,"
          " comparator local rank, off-ground gap, registered pivots/clauses, true losses",
          decorated,192*3**15,len(measured),width,len(model.fiber.logical),len(model.fiber.lanes),
          model.minima.shore_weights,max(incumbent.minima.local_ranks),
          model.law.energy(positive)-model.floor,p,rows,actual,flush=True)


if __name__ == "__main__":
    affine_controls()
    for decorated in (False,True):
        received(decorated)
