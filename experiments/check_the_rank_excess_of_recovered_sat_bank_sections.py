"""Compare equivalent measured row spaces and test the additive native passage price."""

from fractions import Fraction
from random import Random

import networkx as nx

from check_all_named_words_at_the_measured_cover_cutoff import CASES, RegularCover, literal_pair
from check_direction_basis_choices_on_original_planar_sat_words import different_basis, measurement
from check_signed_cover_samples_on_original_sat_prisms import RepeatedRows
from exact_cover_at_the_native_cutoff_of_measured_sat_lanes import MeasuredCoverLanes
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from recovering_the_minimum_weight_section_of_measured_sat_banks import ReceivedBankSection, section_budget


def arithmetic():
    rng = Random(896015)
    counts = [0, 0]
    for n in (2, 4, 8, 16, 38, 76, 304, 9728):
        for _ in range(180):
            t = rng.randrange(n+1)
            bound = 3*min(t, n-t)
            eligible = range(t % 2, bound+1, 2)
            boundary = rng.choice(eligible)
            f = rng.randrange(n+1)
            for site in (False, True):
                s, excess = section_budget(n, t, boundary, f, site)
                base = 7*n+(7*t-boundary)//2
                r = 2*n+31
                p = (7*r+6)*n//2
                assert 16*r*(base+2*s) < 45*p <= 16*r*(base+2*s+2)
                if s < f:
                    assert n-f <= 7*excess - Fraction(135*n, 4*r)
                    counts[1] += 1
                else:
                    counts[0] += 1
    print("exact budget checks, basic-solution and bounded-nullity cases", counts, flush=True)


def physical(decorated):
    graph, _ = triangle_rich_cubic(nx.MultiGraph([(0, 1)] * 3))
    case = independent_set_print(graph, decorated, repeats=1, seed=92113+decorated)
    layout = MeasuredCoverLanes(case.native.printed)
    scoring = RepeatedRows(case, 107)
    evaluations = 0
    for i, triples in enumerate(CASES):
        instance = layout.compile(RegularCover(9, triples))
        original = instance.observations
        changed = different_basis(original, 48149+i)
        previous = None
        for observed in (original, changed):
            reader = ReceivedBankSection(case.native.printed, layout.pins, observed)
            assert (reader.n, reader.rank, len(reader.free)) == (38, 36, 2)
            basic = reader.features(0)
            assert basic.bit_count() <= reader.rank
            summary = {}
            for j in range(1 << len(reader.free)):
                features = reader.features(j)
                price, word = reader.complete(features)
                assert sum(b << k for k, b in enumerate(instance.read(word))) == features
                assert scoring.price(word)[1] == price * 107
                summary[features] = price * 107
                assert (price * 107 <= 40345) == (features.bit_count() <= reader.max_weight)
            assert previous in (None, summary)
            previous = summary
            returned = reader.passing_word()
            assert (returned is not None) == (i == 0)
            if returned is None:
                returned = reader.complete(min(summary, key=summary.get))[1]
            full = reader.complete((1 << 9) - 1 | (sum(b << j for j,b in enumerate(instance.padding)) << 9))[1]
            expected = (40232 if i == 0 else 40660, 41516)
            evaluations += literal_pair(case, 107, (returned, full), expected)
        vertex = layout.order[0]
        residual = instance.feature[vertex]
        # This legal extra constraint can distinguish two completions of the same measured feature.
        hidden = measurement(layout.native, residual[:2], 0)
        try:
            ReceivedBankSection(case.native.printed, layout.pins, original+(hidden,))
        except ValueError as exc:
            assert "within a priced feature section" in str(exc)
        else:
            raise AssertionError("an extra within-bank parity was discarded")
        print("layout, instance, feature rank, free coordinates, exact cap, rank excess, prices",
              decorated, i, reader.rank, len(reader.free), reader.max_weight,
              str(reader.excess), sorted(summary.values()), flush=True)
    return evaluations


if __name__ == "__main__":
    arithmetic()
    print("registered clause evaluations after row-space reconstruction",
          sum(physical(d) for d in (False, True)))
