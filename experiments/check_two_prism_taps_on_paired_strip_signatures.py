"""Both named layouts on a single twenty-column strip. Only one measured sign changes."""

from fractions import Fraction
from random import Random
from types import SimpleNamespace

import networkx as nx

from check_amplified_named_sat_words_from_reversible_preparations import literal_loss
from check_few_field_draws_from_original_numbered_sat_stars import physical_pins
from check_registered_cyclic_planar_sat_words import checked_repeated_words
from check_signed_two_use_matchings_on_both_prism_shores import paired_parity, rejected
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from joining_cyclic_planar_sat_piece_interfaces import NumberedCyclicSAT
from measuring_supported_affine_codes_on_planar_sat_ornaments import physical_spin_check
from planar_independent_sets_in_named_buffered_sat_reference_words import (
    independent_set_print, triangle_rich_cubic,
)
from planar_matchings_with_parities_on_reused_prism_ports import PlaneMatchingReference, PlaneShore
from recovering_measured_strips_of_joined_four_terminal_prism_matchings import (
    StripReference, StripShore,
)
from shore_syndrome_intersections_on_numbered_sat_prisms import ShoreAlphabet, block_profile, kernel_order
from unranking_four_edge_prism_matchings_before_private_edge_pins import FourReference, FourShore


def strip(length):
    """Return the service graph, the compass order, and maps used only by the printer."""
    n = 10*length
    halves = [tuple(range(j, j+5))+tuple(range(n+j, n+j+5)) for j in range(0, n, 5)]
    return nx.ladder_graph(n), (0, n-1, 2*n-1, n), halves


def closed(length=2):
    g, corners, blocks = strip(length)
    first = len(g)
    g = nx.disjoint_union(g, nx.ladder_graph(3))
    other = (0, 2, 5, 3)
    g.add_edges_from((v, first+other[(j+1) % 4]) for j, v in enumerate(corners))
    return g, blocks


def program(graph, halves, switch, *, changed=1):
    """The first B has target one. A chain of L targets reads phase XOR switch."""
    assert 1 <= changed < len(halves)//2
    prism = nx.circular_ladder_graph(2*((len(graph)+5)//6))
    ends = list(prism.edges)
    color = nx.bipartite.color(prism)
    phases = [v for v in prism if not color[v]]
    old = sum(color[v] << v for v in prism)
    checks, private, shared = [], [[] for _ in halves], []
    for side in (0, 1):
        def at(v, j):
            return len(prism)+12*v+(0 if color[ends[v][0]] ^ side else 5)+j
        nominations = {v: min(graph[v]) for v in graph}
        for i, h in enumerate(halves):
            extra = (8, 7) if i % 2 else (2, 7) if 1 <= i//2 <= changed else (6, 7)
            for a, b in ((1, 0), (4, 9), extra):
                nominations[h[a]] = h[b]
                private[i].append(at(h[a], 4))
            nominations[h[0]] = h[5]
            shared.append(at(h[0], 4))
        nominations[halves[0][5]] = halves[0][0]
        if not side:
            rung_probe = at(halves[0][5], 4)
        ports = {}
        for v in graph:
            order = sorted(set(graph[v])-{nominations[v]})+[nominations[v]]
            for w, j in zip(order, (5, 6, 3), strict=True):
                ports[v, w] = at(v, j)
        for v, w in graph.edges:
            sites = [ports[v, w], ports[w, v]]
            if (nominations[v] == w) ^ (nominations[w] == v):
                u = v if nominations[v] == w else w
                sites.append(len(prism)+12*u+int(not (color[ends[u][0]] ^ side)))
            checks.append((sites, 0))
    # Across both phases each six-site XOR is unchanged on the six complementary
    # duplicates at offset 2. Couple actual rows, using each copy only once.
    moving = list(range(2, 2*changed+1, 2))
    path = [0]+[i for i in reversed(range(1, len(private))) if i not in moving]+moving
    previous = []
    for i in path:
        row = private[i]+previous
        if i == moving[0]:
            row.append(phases[0])
            checks.append((row, switch ^ 1))
        else:
            checks.append((row, 0))
        previous = [v-2 for v in private[i]]
    checks.append((shared, 0))
    used = [v for sites, _ in checks for v in sites]
    probes = phases[1], rung_probe
    assert len(set(used).union(probes)) == len(used)+2
    return prism, old, checks, probes


def typed(graph, halves, switch, *, changed=1):
    prism, old, checks, _ = program(graph, halves, switch, changed=changed)
    law = SimpleNamespace(n=len(prism), ends=list(prism.edges))
    return law, old, [(0, sum(1 << v for v in sites), b) for sites, b in checks]


def observed(case, bit, tap):
    _, _, rows, probes = program(*closed(), bit)
    obs = tuple(row for sites, rhs in rows for row in paired_parity(case, sites, rhs))
    names, offset = physical_spin_check(case, (probes[tap],), 0)
    obs += tuple(((names[j], names[j+1]), offset if not j else 0) for j in range(0, 28, 2))
    assert len({v for pair, _ in obs for v in pair}.union(names[-2:])) == 2*len(obs)+2
    return obs, tuple(names[-2:])


def typed_check():
    graph, halves = closed()
    for bit in (0, 1):
        law, old, rows = typed(graph, halves, bit)
        for phase, x in enumerate((old, old ^ ((1 << law.n)-1))):
            s = StripShore(law, x, rows, limit=3)
            print("typed", bit, phase, s.key, s.rank, s.constant, s.join.count)
            assert s.key == (3, -2, 20, 10) and s.rank == 5 and s.constant == 9
            assert s.join.count == (989 if phase ^ bit else 1022)
            assert s.mass() == PlaneShore(law, x, rows).mass()
            assert "no recognized" in rejected(lambda: FourShore(law, x, rows, limit=3))
            assert FourShore(law, x, rows, limit=5).mass() == s.mass()
    for length in (3, 4, 5):
        before = None
        for bit in (0, 1):
            law, old, rows = typed(*closed(length), bit, changed=length-1)
            if before is not None:
                assert sum(a != b for a, b in zip(rows, before, strict=True)) == 1
            before = rows
            s = StripShore(law, old, rows, limit=3)
            assert s.key == (3, -length, 10*length, 10) and s.rank == 2*length+1
            assert 2*s.join.count == 73*(28-bit)**(length-1)+7*bit
            print("linked", length, bit, s.key, s.rank, s.join.count)

def raw(decorated):
    prism, _, _, _ = program(*closed(), 0)
    rich, _ = triangle_rich_cubic(prism)
    case = independent_set_print(rich, decorated, repeats=1, seed=56113+decorated)
    pins = physical_pins(case, case.frame(0, Random(227)))
    repeats = 2*len(rich)+31
    inputs = {(tap, bit): observed(case, bit, tap) for tap in (0, 1) for bit in (0, 1)}
    printed = case.native.printed
    del case
    reader = NumberedCyclicSAT(printed)
    print("registered", decorated, repeats, len(printed))
    q = grid_weight(COLD_CELL)**repeats
    words = []
    for tap in (0, 1):
        for bit in (0, 1):
            obs, query = inputs[tap, bit]
            if bit:
                names, oldtap = inputs[tap, 0]
                assert query == oldtap and [p for p, _ in obs] == [p for p, _ in names]
                assert sum(a != b for a, b in zip(obs, names, strict=True)) == 1
            model = StripReference(reader, pins, obs, weight=q, limit=3)
            assert all(s.key == (3, -2, 20, 10) and s.rank == 5 for s in model.shores)
            if not bit:
                assert "no recognized" in rejected(lambda: FourReference(reader, pins, obs, weight=q, limit=3))
                assert "budget" in rejected(lambda: PlaneMatchingReference(reader, pins, obs, weight=q, limit=3))
            # Check the named event by the full unsplit character calculation.
            other = PlaneMatchingReference(reader, pins, obs, weight=q, limit=5)
            high = PlaneMatchingReference(reader, pins, obs+((query, 1),), weight=q, limit=6)
            p = Fraction(high.g*high.fiber.lift_count, other.g*other.fiber.lift_count)
            widths = []
            for s in model.shores:
                directions = ShoreAlphabet(model.law, s.old, model.fiber).directions
                grouped, _ = kernel_order(directions)
                widths.append(min(max(block_profile(directions, order)[0])
                                  for order in (grouped, tuple(range(len(directions))))))
            expected = Fraction(((989, 1022), (1577, 1586))[tap][bit], 2011)
            print("tap", decorated, tap, bit, len(obs), query, widths, [s.mass() for s in other.shores], p)
            assert p == expected and model.g == other.g == 9*2011
            assert sorted(s.mass() for s in model.shores) == [8901, 9198]
            assert model.fiber.logical_count*q < Fraction(1, 2**1000)
            rng = Random(2483+2*tap+bit)
            print("sample", model.draw_pair(query, rng))
            del other, high
            loss, full = reader.native.complete(model.draw(rng))
            assert all(full[v] == b for v, b in pins.items())
            assert all(full[u] ^ full[v] == b for (u, v), b in obs)
            assert literal_loss(printed, full, set(full)) == loss
            print("literal", decorated, tap, bit, loss)
            if not tap:
                words.append(full)
            del model, full
    print("full phase", decorated, checked_repeated_words(reader.native, reader.fibers.pinned, repeats, words))


if __name__ == "__main__":
    typed_check()
    for layout in (False, True):
        raw(layout)
