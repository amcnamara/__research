"""Recount the signed prism probes on both numbered layouts and check the unate bound."""

from fractions import Fraction
from itertools import product
from random import Random

import networkx as nx

from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_two_unmeasured_names_in_a_guarded_sat_prism import sector_count
from disjoint_name_pairs_at_the_original_planar_sat_floor import physical_port_equations, port_layout
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from named_parities_on_observed_planar_sat_fibers import NamedParityFiber
from planar_independent_sets_in_named_buffered_sat_reference_words import independent_set_print, triangle_rich_cubic
from two_unmeasured_sat_names_in_a_parsimonious_prism import ComparedPrismReference


def readout(case, left, right):
    first, first_offset = physical_spin_check(case, (left,), 0)
    second, second_offset = physical_spin_check(case, (right,), 0)
    assert len(first) == len(second) == 30
    internal = tuple(((bundle[index], bundle[index + 1]), 0)
                     for bundle in (first, second) for index in range(0, 28, 2))
    bridge = ((first[28], second[28]), first_offset ^ second_offset)
    return internal + (bridge,), (first[29], second[29])


def biased_block(ports, signs, length):
    comparisons = [(ports[3][0], ports[4][0], 0)]
    exposed = []
    for position, sign in enumerate(signs):
        start = 5 + position * (2 + length)
        primary, opposite = ports[start], ports[start + 1]
        comparisons.extend(((primary[0], ports[3 + position][2], 0),
                            (primary[1], opposite[0], 1),
                            (opposite[1], ports[start + 2][0], 1 ^ sign)))
        comparisons.extend((ports[index][1], ports[index + 1][0], 0)
                           for index in range(start + 2, start + 1 + length))
        exposed.append(primary[3])
    return comparisons, exposed


def relay(ports, signs):
    comparisons = [(ports[3 + index][1], ports[4 + index][0], sign)
                   for index, sign in enumerate(signs)]
    return comparisons, (ports[3][0], ports[3 + len(signs)][1])


def numbered(decorated):
    prism, guards, *_ = port_layout(0, (), prism_side=6)
    shore = nx.bipartite.color(prism)
    ports = []
    for index, (left, _) in enumerate(prism.edges()):
        start = len(prism) + 12 * index + (0 if shore[left] else 5)
        ports.append((start + 3, start + 4, start + 5, start + 2))
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=81391 + decorated)
    reader = NumberedCyclicSAT(case.native.printed)
    pins = physical_pins(case, case.frame(0, Random(9203)))
    model = ComparedPrismReference(reader, pins, physical_port_equations(case, guards),
                                   weight=grid_weight(COLD_CELL) ** (2 * len(rich) + 31))

    def count(comparisons, exposed):
        extra, probe = readout(case, *exposed)
        observations = physical_port_equations(case, (*guards, *comparisons)) + extra
        names = {name for pair, _ in observations for name in pair}
        assert len(names) == 2 * len(observations) and names.isdisjoint(probe)
        assert len(set(probe)) == 2 and (names | set(probe)).isdisjoint(pins)
        totals = [sector_count(model, NamedParityFiber(reader.native, model.ref,
                                                      observations + ((probe, bit),)))
                  for bit in (0, 1)]
        return observations, probe, Fraction(totals[0], sum(totals))

    for width, build in ((2, lambda signs: biased_block(ports, signs, 4)),
                         (4, lambda signs: relay(ports, signs))):
        baseline, addresses, _ = count(*build((0,) * width))
        values = []
        for signs in product((0, 1), repeat=width):
            observed, query, equal = count(*build(signs))
            assert query == addresses
            assert [pair for pair, _ in observed] == [pair for pair, _ in baseline]
            assert sum(now != old for now, old in zip(observed, baseline, strict=True)) == sum(signs)
            if width == 2:
                first, second = (Fraction(16) if sign else Fraction(1, 16) for sign in signs)
                assert equal == (2 + first * second) / (1 + (1 + first) * (1 + second))
            else:
                assert equal == int(sum(signs) % 2 == 0)
            values.append(str(equal))
        print("decorated, signs, addresses, equal masses", decorated, width, addresses, values, flush=True)


def cube_bound():
    width = 4
    size = 1 << width
    edges = [(word, word | (1 << position)) for word in range(size)
             for position in range(width) if not (word >> position) & 1]
    increases = []
    for table in range(1 << size):
        bits = [(table >> word) & 1 for word in range(size)]
        if all(bits[left] <= bits[right] for left, right in edges):
            increases.append(2 * sum(bits[left] != bits[right] for left, right in edges))
    bound = sum(abs(2 * word.bit_count() - width) for word in range(size))
    assert len(increases) == 168 and max(increases) == bound == 24
    print("monotone tables, maximum total influence", len(increases), Fraction(bound, size))


if __name__ == "__main__":
    cube_bound()
    numbered(False)
    numbered(True)
