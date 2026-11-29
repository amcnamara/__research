"""Actual fixed routing, received signed CNFs, parity propagation, and verifier scores."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from boolean_gates_in_four_lift_matchings import clean_module_groups
from check_companion_width_on_one_four_corner_matrix import actual_template
from check_recover_old_clauses_from_robust_reprints import print_rows
from companion_width_on_one_four_corner_matrix import CompanionLayout
from counting_logic_through_reference_hubs import four_corners
from native_reprint_of_robust_matching_losses import reprinted_clauses
from recover_old_clauses_from_robust_reprints import RecoveredSource, energy_interval
from robust_matching_repairs_on_four_row_lifts import RobustMatchingLift, colored_links
from stable_signed_colors_on_robust_reprints import translated_links
from third_shore_marks_on_the_common_matrix import MARKS, price_pinned_source, received_readout, short_conflict


def raw_port_pairs():
    module = [[13*s+j for j in range(13)] for s in range(3)]
    coords = {module[s][j]: 6*s+j for s in range(3) for j in range((6, 6, 3)[s])}
    pairs = set()
    for triple, _ in clean_module_groups(module):
        for a, b in combinations(triple, 2):
            if a in coords and b in coords:
                pairs.add(tuple(sorted((coords[a], coords[b]))))
    assert all(((a, b) in pairs) == (a//6 != b//6 and a%6 != b%6)
               for a, b in combinations(range(15), 2))
    return pairs


def marks_at(side, links):
    masks = [0]*side**2
    for a, b, color in links(side):
        flag = 1 << color
        assert a != b and not (masks[a] & flag or masks[b] & flag)
        masks[a] |= flag
        masks[b] |= flag
    pairs = raw_port_pairs()
    @cache
    def signature(mask):
        count = sum(bool(mask >> a & 1 and mask >> b & 1) for a, b in pairs)
        return mask.bit_count(), count
    return [signature(mask) for mask in masks]


def independent_routing(side):
    """Directly build translation orbits of unordered pairs without using the production layout."""
    def shift(u):
        x, y = divmod(u, side)
        return side*x+(y+side//2) % side
    orbits = set()
    for x, y in product(range(side), repeat=2):
        u = side*x+y
        for a, b in ((x+2*y, y), (x+2*y+1, y), (x, y+2*x), (x, y+2*x+1)):
            v = side*(a % side)+(b % side)
            if u != v:
                orbits.add(min(tuple(sorted((u, v))), tuple(sorted((shift(u), shift(v))))))
    used = [0]*side**2
    for u, v in sorted(orbits):
        other = tuple(sorted((shift(u), shift(v))))
        color = next(c for c in range(15) if not ((used[u] | used[v]) >> c & 1))
        for a, b in sorted({(u, v), other}):
            used[a] |= 1 << color
            used[b] |= 1 << color
            yield a, b, color


def routing_tables():
    records = []
    for side in (12, 384):
        tags = marks_at(side, translated_links)
        assert tags == marks_at(side, independent_routing)
        half = len(tags)//2
        counts = [(k, tags[:half].count(k), tags[half:].count(k)) for k in sorted(MARKS)]
        assert counts == ([((6, 6), 0, 0), ((7, 9), 0, 6)] if side == 12
                          else [((6, 6), 0, 66), ((7, 9), 0, 140)])
        run = side//12
        for v in (0, 1):
            votes = []
            index = 0
            for u in (0, 1):
                charge = u ^ v
                corners = four_corners((1, 2, 3), charge)
                roles = [clause for clause, _, _, x in actual_template(charge) if x == 5]
                for _ in range(6*run*2*run):
                    for clause in roles:
                        if tags[index] in MARKS:
                            votes.append(1 ^ (sum(x > 0 for x in corners[clause]) % 2))
                        index += 1
            assert index == side**2 and len(votes) == sum(c for _, _, c in counts)
            assert set(votes) == {v}
        records.append((side, counts))
    return records


def matrix_fixture():
    layout = CompanionLayout(1, 1)
    edges = [(i % 3, i % 3) for i in range(18)]
    charges = [(i//3) % 2 for i in range(18)]
    template = actual_template(0)
    c, g, m, _ = next(entry for entry in template if entry[3] == 3 and entry[2] in (1, 3))
    ref_slot = [(c, g, m) for c, g, m, x in template if x == 0].index((c, g, m-1))
    first_marks, results = None, []
    for rhs, expected in (([0]*18, 0), (charges, 72)):
        lift = layout.lift(edges, rhs)
        refs = lift.occurrences[0]
        inventory = [lift.gates[m//6][0] == lift.gates[m//6][1] for m in refs]
        if first_marks is None:
            first_marks = inventory
        assert inventory == first_marks and len(refs) == 5184
        picks = [lift.labels[refs[i] ^ 1] for i in (ref_slot, 6*36+ref_slot)]
        assert (picks[0] != picks[1]) == bool(expected)
        clause_at = {g: k for k, (l, h) in enumerate(lift.clause_gates) for g in range(l, h)}
        pins = {}
        for csite in range(layout.width):
            for v in (0, 1):
                wire = 1+4*layout.width+2*csite+v
                hubs = lift.hubs[wire]
                # Get seams from the actual fiber identifications and adjacency from actual triples.
                occurrences = Counter(f for hub in hubs for shore in lift.modules[hub] for f in shore)
                votes = []
                for i, hub in enumerate(hubs):
                    module = lift.modules[hub]
                    seams = {f for shore in module for f in shore if occurrences[f] == 2}
                    adj = {tuple(sorted(pair)) for row, _ in clean_module_groups(module)
                           for pair in combinations(row, 2) if all(f in seams for f in pair)}
                    if (len(seams), len(adj)) in MARKS:
                        gate = lift.occurrences[wire][i]//6
                        ordinary = lift.clauses[clause_at[gate]]
                        votes.append(1 ^ (sum(x > 0 for x in ordinary) % 2))
                assert votes == [v]*6
                pins[wire] = v
        for a in (19, 25):
            src = RecoveredSource(lift.clauses, len(lift.gates), 4*len(lift.base), 16*a*len(lift.base), a)
            result = price_pinned_source(src, pins)
            assert (result.old_word is None) == bool(expected)
            lo, hi = result.interval
            assert hi-lo < F(1, 1 << 25)
            elo, ehi = energy_interval(src, expected, expected)
            assert lo <= elo <= ehi <= hi
            if result.old_word is not None:
                assert all(any(result.old_word[abs(l)] ^ (l < 0) for l in c) for c in src.clauses)
            results.append((a, expected, result.squarings, len(src.clauses)))
    return results


def signed_walks(rng):
    tested = 0
    for n in range(2, 9):
        for _ in range(24):
            edges = [(a, b, rng.randrange(2)) for a, b in combinations(range(n), 2) if rng.randrange(3)]
            good = any(all((w >> a ^ w >> b) & 1 == q for a, b, q in edges) for w in range(1 << n))
            assert short_conflict(edges)[0] == (not good)
            tested += 1
    for length in range(3, 75):
        edges = [(i, (i+1) % length, int(i == 0)) for i in range(length)]
        assert short_conflict(edges) == (True, (length-1).bit_length())
    return tested, 72


def compact_links(side):
    if side != 4:
        raise ValueError("the finite control has a side-four third wire")
    reassign = {4: 6, 6: 9, 9: 4, 5: 7, 7: 5}
    return [(u, v, reassign.get(c, c)) for u, v, c in colored_links(side)]


def microscopic_calibration(charge, decorated):
    # Two four-corner packets share the same three old names. In both cases the two
    # marked C occurrences belong to the zero-charge packet under this legal ordering.
    base = four_corners((1, 2, 3), 0)+four_corners((1, 2, 3), charge)
    clauses = [base[j] for j in (0, 1, 4, 5, 2, 3, 6, 7)]
    assert [i for i, tag in enumerate(marks_at(4, compact_links)) if tag in MARKS] == [5, 7]
    lift = RobustMatchingLift(clauses, 13, wire_routings={3: compact_links})
    raw = reprinted_clauses(lift)
    rows = print_rows(raw, 2*lift.fibers, decorated, 235+charge+2*decorated)
    answer = received_readout(rows)
    assert list(answer.third_values.values()) == [1]
    assert (answer.old_word is None) == bool(charge)
    assert answer.interval[1]-answer.interval[0] < F(1, 1 << 25)
    return 16*(25 if decorated else 19)*len(lift.base)


if __name__ == '__main__':
    args = ArgumentParser()
    args.add_argument('--microscopic', choices=('bare', 'decorated', 'both'))
    opt = args.parse_args()
    if opt.microscopic:
        for decorated in (False, True):
            if opt.microscopic in ('both', 'decorated' if decorated else 'bare'):
                for charge in (0, 1):
                    print('Scrambled microscopic calibration (decorated, RHS, actual rows):',
                          decorated, charge, microscopic_calibration(charge, decorated), flush=True)
    else:
        print('Routed hub signatures (side, type, first and second half):', routing_tables(), flush=True)
        print('Random signed graphs and increasing odd-return lengths:', signed_walks(Random(478300)), flush=True)
        print('Genuine small common-matrix print (printer, old optimum, squarings, clauses):',
              matrix_fixture(), flush=True)
