"""Check exchanged seams, Euler factors, the literal gauge transport and complete printed decisions."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from random import Random

from check_companion_width_on_one_four_corner_matrix import full_native
from check_recover_old_clauses_from_robust_reprints import canonical, print_rows
from companion_width_on_one_four_corner_matrix import CompanionLayout
from native_reprint_of_robust_matching_losses import reprinted_clauses
from sampler_local_views import mgg_edges
from short_port_words_on_the_robust_reference import ACTIONS, ShortWordOldFormula
from stable_signed_colors_on_robust_reprints import reference_translate
from symmetric_readable_reference_routing import (
    TWELVE, compile_formula, consistent_clause_parities, factor_colors, half_orbits, invariant_readable_links,
)


def masks():
    allowed = [13*(c//6)+c%6 for c in TWELVE]
    bad = set()
    checks = 0
    for action in ACTIONS:
        if not any(action[p] == p for p in (12, 25, 38)):
            continue
        for size in range(13):
            for subset in combinations(allowed, size):
                if set(subset) == {action[p] for p in subset} and any(action[p] != p for p in subset):
                    bad.add(subset)
                checks += 1
    assert bad == {(14, 17, 18)}
    return checks, sorted(bad)


def check_assignment(edges, colors):
    seen = set()
    for (a, b), color in zip(edges, colors, strict=True):
        assert a != b and color in TWELVE
        for v in (a, b):
            assert (v, color) not in seen
            seen.add((v, color))


def quotient_controls():
    records = []
    for side in (2, 4, 8, 12, 24, 72, 192, 384):
        actual = {tuple(sorted(edge)) for edge in mgg_edges(side)}
        links = list(invariant_readable_links(side))
        table = {(a, b):c for a, b, c in links}
        assert set(table) == actual and len(table) == len(links)
        check_assignment(table.keys(), table.values())
        assert all(c == table[tuple(sorted((reference_translate(a, side), reference_translate(b, side))))]
                   for (a, b), c in table.items())
        _, quotient, lifts = half_orbits(side)
        mult = Counter(tuple(sorted(ends)) for ends in quotient)
        exchanged = sum(len(pair) == 1 for pair in lifts)
        doubled = sum(k == 2 for k in mult.values())
        if side >= 8:
            assert exchanged == doubled == side and max(mult.values()) == 2
        records.append((side, len(links), exchanged, doubled))
    # The 8-regular three-vertex multigraph attains twelve and forces an odd cycle.
    triangle = [(a, b) for a, b in ((0, 1), (1, 2), (2, 0)) for _ in range(4)]
    choice = factor_colors(3, triangle)
    assert len(set(choice)) == 12
    check_assignment(triangle, choice)
    return records


def old_decisions():
    rng = Random(818367)
    count = 0
    for n in range(3, 10):
        for _ in range(40):
            old = [tuple(v*(1 if rng.randrange(2) else -1) for v in rng.sample(range(1, n+1), 3))
                   for _ in range(rng.randint(1, 2*n+1))]
            brute = any(all(sum(bits[abs(v)-1] for v in c) % 2 == sum(v > 0 for v in c) % 2 for c in old)
                        for bits in product(range(2), repeat=n))
            assert consistent_clause_parities(iter(old)) == brute
            count += 1
    assert not consistent_clause_parities([(1, 1, 2)])
    layout = CompanionLayout(1, 1)
    edges = [(j % 3, j % 3) for j in range(18)]
    for flag in (False, True):
        rhs = [(j//3) % 2 if flag else 0 for j in range(18)]
        assert consistent_clause_parities(layout.clauses(edges, rhs)) == (not flag)
    return count, 2*32*layout.rows


def microscopic(symmetric, decorated):
    if symmetric:
        # All ten clauses have two positive literals, filling exactly ten reference rows of length ten.
        old = ((-1, 2, 3), (-1, 4, 5), (2, -4, 5), (3, 4, -5), (1, -2, 3))*2
    else:
        # The eight corners leave nine blank positions on the side-nine reference.
        old = tuple(tuple(i if b else -i for i, b in enumerate(w, 1)) for w in product(range(2), repeat=3))
    lift = compile_formula(old)
    assert (lift.reference_links is invariant_readable_links) == symmetric
    rows = print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, 1054+2*decorated+symmetric)
    decoded = ShortWordOldFormula.from_print(rows)
    assert decoded.orders is not None
    code = decoded.least_code()
    assert canonical(code) == canonical(old)
    assert consistent_clause_parities(code) == consistent_clause_parities(old) == symmetric
    return len(lift.occurrences[0]), len(lift.hubs[0]), 16*(25 if decorated else 19)*len(lift.base)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--microscopic', choices=('bare', 'decorated'))
    args = parser.parse_args()
    if args.microscopic:
        for branch in (True, False):
            print('Symmetric branch, occupations, total hubs, literal clauses:', branch,
                  microscopic(branch, args.microscopic == 'decorated'), flush=True)
    else:
        print('Occupied hub automorphism and mask comparisons; ambiguous mask:', masks(), flush=True)
        print('Side, original colored edges, singleton and parallel quotient orbits:', quotient_controls(), flush=True)
        print('Brute parity comparisons and actual companion clauses:', old_decisions(), flush=True)
        print('Both physical sheet maps on the new compiler:', full_native(compile_formula), flush=True)
