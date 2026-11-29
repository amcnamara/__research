"""Independent quotient counts, received fiber adjacencies and fully scrambled signed inputs."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from random import Random

from charge_colors_on_the_common_matrix_low_wires import low_template, received_low_readout
from check_recover_old_clauses_from_robust_reprints import print_rows
from check_two_half_translations_on_common_matrix_wires import symmetric_third_links
from companion_width_on_one_four_corner_matrix import CompanionLayout
from native_reprint_of_robust_matching_losses import reprinted_clauses
from recover_old_clauses_from_robust_reprints import RecoveredSource, energy_interval
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from stable_signed_colors_on_robust_reprints import translated_links
from third_shore_marks_on_the_common_matrix import price_pinned_source


def independent_quotient(side):
    """Neighbors on the full simple graph before projection. Keep quotient multiplicities."""
    half = side // 2
    vertices = [(x, y) for x in range(side) for y in range(half)]
    neighbors = []
    for x, y in vertices:
        raw = set()
        for sign, offset in product((-1, 1), (0, 1)):
            raw.add(((x + sign*(2*y+offset)) % side, y))
            raw.add((x, (y + sign*(2*x+offset)) % side))
        raw.discard((x, y))
        neighbors.append([r*half+c%half for r, c in raw])
    quarters = [4*x//side for x, _ in vertices]
    colors = [int(q in (1, 2)) for q in quarters]
    trace = []
    packets = []
    for _ in range(7):
        groups = defaultdict(list)
        for i, c in enumerate(colors):
            groups[c].append(i)
        bad = [idx for idx in groups.values() if len({quarters[i] for i in idx}) > 1]
        unresolved = {i for idx in bad for i in idx}
        trace.append((len(groups), len(bad), 2*len(unresolved)))
        if side == 384:
            # A half-row boundary falls between packets, and translation preserves the slots.
            marks = [sum(i not in unresolved for i in range(j, j+6))
                     for j in range(0, len(vertices), 6)]
            packets.append((2*marks.count(0), min(marks)))
        if not bad:
            break
        before = colors
        hist = [(before[i], tuple(sorted(Counter(before[w] for w in ns).items())))
                for i, ns in enumerate(neighbors)]
        ranking = {v: j for j, v in enumerate(sorted(set(hist)))}
        colors = [ranking[v] for v in hist]
    assert len(set(colors)) == len(vertices)
    return trace, packets


def template_controls():
    expected = [(2, 2, 147456), (30, 16, 147052), (820, 428, 142028),
                (37828, 6396, 76152), (73364, 146, 852), (73724, 2, 8), (73728, 0, 0)]
    for side in (4, 12, 384):
        trace, packets = independent_quotient(side)
        assert low_template(side).trace == trace
    assert trace == expected
    assert [m for m, _ in packets] == [24576, 24492, 20812, 1212, 0, 0, 0]
    assert packets[4:] == [(0, 3), (0, 5), (0, 6)]
    return trace, packets


def permuted_wiring(side):
    return [(a, b, (7*c+4) % 15) for a, b, c in colored_links(side)]


def compact_sources(perfect):
    clauses = []
    for u, v in product(range(2), repeat=2):
        charge = u ^ v
        if perfect:
            for a in (0, 1):
                clauses.extend([(1+a, 3+(a ^ u), (5+v)*(1 if charge else -1))]*2)
        else:
            for ap, bp in product(range(2), repeat=2):
                copies = 1 + ((ap == bp) ^ bool(v))
                cp = charge ^ ap ^ bp
                clauses.extend([((1 if ap else -1), (2 if bp else -2),
                                 (3+v)*(1 if cp else -1))]*copies)
    return clauses


def microscopic(perfect, decorated):
    old = compact_sources(perfect)
    n = max(abs(x) for c in old for x in c)
    losses = [sum(not any(bits[abs(x)-1] ^ (x < 0) for x in c) for c in old)
              for bits in product(range(2), repeat=n)]
    assert min(losses) == (0 if perfect else 3)
    if not perfect:
        assert set(losses) == {3} and len(old) == 24
    lift = RobustMatchingLift(old, 13, wire_routings={i:permuted_wiring for i in range(1, n+1)})
    a = 25 if decorated else 19
    m = 16*a*len(lift.base)
    source = RecoveredSource(old, len(lift.gates), 4*len(lift.base), m, a)
    rows = print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, 341+2*perfect+decorated)
    answer = received_low_readout(rows)
    assert sorted(answer.third_values.values()) == [0, 1]
    assert (answer.old_word is not None) == perfect
    assert answer.interval == energy_interval(source, min(losses), min(losses))
    assert answer.interval[1]-answer.interval[0] < Fraction(1, 1 << 25)
    return len(losses), min(losses), m


def small_matrix(rng):
    layout = CompanionLayout(1, 1)
    edges = [(e % 3, e % 3) for e in range(layout.rows)]
    results = []
    for perfect in (True, False):
        rhs = [0 if perfect else (e//3) % 2 for e in range(layout.rows)]
        old = layout.clauses(edges, rhs)
        low = range(1, 4*layout.width+1)
        third = range(low.stop, 6*layout.width+1)
        routings = {w:symmetric_third_links for w in third}
        routings.update({w:permuted_wiring if w % 2 else colored_links for w in low})
        lift = RobustMatchingLift(old, 13, reference_links=translated_links, wire_routings=routings)
        owners = {g:c for c, bounds in enumerate(lift.clause_gates) for g in range(*bounds)}
        pins = {}
        for wire in low:
            hubs = list(lift.hubs[wire])
            rng.shuffle(hubs)
            seams = defaultdict(list)
            charges, third_at = [], []
            for i, h in enumerate(hubs):
                for shore in lift.modules[h]:
                    for fiber in shore:
                        seams[fiber].append(i)
                module = lift.occurrences[wire][h-lift.hubs[wire].start]
                clause = old[owners[module//6]]
                third_at.append(abs(clause[2]))
                charges.append(sum(x > 0 for x in clause) % 2)
            graph = [[] for _ in hubs]
            for ends in seams.values():
                if len(ends) == 2:
                    a, b = ends
                    graph[a].append(b)
                    graph[b].append(a)
                else:
                    assert len(ends) == 1
            quarters = low_template(12).read(graph, charges)
            for h, q, w in zip(hubs, quarters, third_at):
                assert q == (h - lift.hubs[wire].start)//36
                assert pins.setdefault(w, q % 2) == (w-third.start) % 2 == q % 2
        assert pins.keys() == set(third)
        for a in (19, 25):
            source = RecoveredSource(old, len(lift.gates), 4*len(lift.base), 16*a*len(lift.base), a)
            answer = price_pinned_source(source, pins)
            opt = 0 if perfect else 72
            exact = energy_interval(source, opt, opt)
            assert answer.interval[0] <= exact[0] <= exact[1] <= answer.interval[1]
            assert answer.interval[1]-answer.interval[0] < Fraction(1, 1 << 25)
            assert (answer.old_word is not None) == perfect
            results.append((a, opt, len(low)*144))
    return results


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--microscopic', choices=('bare', 'decorated', 'both'))
    parser.add_argument('--promise', choices=('perfect', 'far', 'both'), default='both')
    args = parser.parse_args()
    if args.microscopic:
        for perfect, decorated in product((True, False), (False, True)):
            if (args.microscopic in ('both', 'decorated' if decorated else 'bare')
                    and args.promise in ('both', 'perfect' if perfect else 'far')):
                print('Scrambled signed CNF (perfect, decorated, old words, optimum, printed rows):',
                      perfect, decorated, microscopic(perfect, decorated), flush=True)
    else:
        print('Full and quotient refinements; packets without a unique mark and least marks:',
              template_controls(), flush=True)
        print('Genuine routed companion (printer, old optimum, occupied low hubs):',
              small_matrix(Random(319533)), flush=True)
