"""Test shear masks, numbered formulas, native circuits, and the first literal's parity."""

from argparse import ArgumentParser
from collections import Counter
from itertools import chain, product
from random import Random

from arithmetic_routing_and_numbered_native_rows import (
    PALETTES, IndexedNativePrint, arithmetic_links, compile_formula, incident_ports,
)
from check_companion_width_on_one_four_corner_matrix import full_native
from check_recover_old_clauses_from_robust_reprints import canonical, print_rows
from check_sat_loss_at_five_row_junctions import print_native
from native_reprint_of_robust_matching_losses import reprinted_clauses
from sampler_local_views import mgg_edges
from short_port_words_on_the_robust_reference import ACTIONS, ShortWordOldFormula
from stable_signed_colors_on_robust_reprints import reference_translate
from symmetric_readable_reference_routing import consistent_clause_parities


def verify_masks():
    palette = tuple(chain.from_iterable(PALETTES))
    point = lambda c: 13 * (c // 6) + c % 6
    totals = Counter()
    for data in product((False, True), repeat=12):
        subset = [c for c, bit in zip(palette, data) if bit]
        points = {point(c) for c in subset}
        bad = [a for a in ACTIONS if {a[p] for p in points} == points and any(a[p] != p for p in points)]
        anchored = [a for a in bad if any(a[v] == v for v in (12, 25, 38))]
        assert not anchored or sorted(subset) == [7, 10, 11]
        counts = [len(set(g) & set(subset)) for g in PALETTES]
        if 6 <= len(points) <= 8 and counts[2:] == [2, 2] and max(counts[:2]) <= 2:
            assert not bad
            totals['blank admissible masks'] += 1
        if bad:
            totals['all moving masks of size 6..8'] += int(6 <= len(points) <= 8)
        totals['action and mask pairs'] += len(ACTIONS)
    assert totals['all moving masks of size 6..8'] == 47
    return dict(totals)


def verify_sides():
    totals = Counter()
    for q in (*range(1, 65), 72, 193, 384):
        edges = {tuple(sorted(edge)) for edge in mgg_edges(q)}
        printed = 0
        for u in range(q*q):
            entries = list(incident_ports(q, u))
            assert len(entries) == len(dict(entries)) == len({c for _, c in entries})
            if q % 2 == 0:
                v = reference_translate(u, q)
                assert {(reference_translate(w, q), c) for w, c in entries} == set(incident_ports(q, v))
            if q >= 9 and u >= q*(q-2):
                ports = {c for _, c in entries}
                assert len(ports) >= 6 and all(len(ports & set(g)) == 2 for g in PALETTES[2:])
                totals['possible padding sites'] += 1
            for v, c in entries:
                if u >= v:
                    continue
                assert (u, v) in edges and dict(incident_ports(q, v))[u] == c
                printed += 1
        assert printed == len(edges)
        totals['edges'] += printed
        totals['sides'] += 1
    return dict(totals)


def verify_numbering():
    mixed = ((-19, 5, 71), (-19, 5, 71), (-5, 19, -71), (101, 71, 5))
    old_inputs = [(tuple(v * s for v, s in zip((1, 2, 3), signs)),)
                  for signs in product((-1, 1), repeat=3)]
    old_inputs.extend((mixed, tuple(tuple(v * 2**120 for v in reversed(c)) for c in reversed(mixed))))
    rng = Random(49265)
    totals = Counter()
    for old in old_inputs:
        lift = compile_formula(old)
        forward = IndexedNativePrint(old, False)
        assert forward.groups == len(lift.base) and forward.fibers == lift.fibers
        assert not (forward.replacement.keys() & set(forward.replacement.values()))
        for index, expected in enumerate(lift.base):
            assert forward.group(index) == expected
        for mod, module in enumerate(lift.modules):
            for shore, cells in enumerate(module):
                assert [forward.fiber(mod, shore, i) for i in range(len(cells))] == cells
                totals['compact fiber incidences'] += len(cells)
        expected = tuple(reprinted_clauses(lift))
        assert all(forward.ordinary_clause(i) == row for i, row in enumerate(expected))
        for decorated in (False, True):
            native = IndexedNativePrint(old, decorated)
            row_len = native.block_size
            # Use the literal native template with source references and private names
            # transported independently to their block addresses.
            _, sentinel_last, (template,) = print_native(((1, 2, 3),), decorated)
            for j in (0, len(expected)-1, *(rng.randrange(len(expected)) for _ in range(36))):
                names = [*expected[j], native.anchor]
                names += [native.anchor + j*(sentinel_last-4) + t for t in range(1, sentinel_last-3)]
                for i, row in enumerate(template):
                    assert native.row(j*row_len+i) == tuple(names[abs(x)-1] * (1 if x > 0 else -1) for x in row)
                    totals['microscopic row lookups'] += 1
        totals['base groups'] += len(lift.base)
        totals['ordinary signed clauses'] += len(expected)
    return dict(totals)


def verify_anchor():
    controls = 0
    rng = Random(499707)
    for n in range(1, 10):
        m = 6*n*n - n
        for k in range(n+1):
            marked = set(rng.sample(range(n), k))
            old = tuple(((3*i+1) * (1 if i in marked else -1), -3*i-2, -3*i-3) for i in range(m))
            for decorated in (False, True):
                native = IndexedNativePrint(old, decorated)
                first = native.row(0)[0]
                if k == 0 and not decorated:
                    baseline = first
                assert first == baseline + 698*k
                assert ((first >> 1) ^ (baseline >> 1)) & 1 == k % 2
                assert native.groups == 1340*m + 156*(6*n)**2 + 1216*k
                assert (first >= baseline + 698*((n+1)//2)) == (2*k >= n)
                controls += 1
    return controls


def verify_literal(decorated):
    old = ((-1, -2, -3),)
    lift = compile_formula(old)
    indexed = IndexedNativePrint(old, decorated)
    anchor, sites, blocks = print_native(tuple(reprinted_clauses(lift)), decorated)
    assert (anchor, sites) == (indexed.anchor, indexed.sites)
    count = 0
    for i, row in enumerate(chain.from_iterable(blocks)):
        assert indexed.row(i) == row
        count += 1
    assert count == indexed.rows
    return count, sites


def verify_decoder(decorated):
    old = tuple(tuple(v if b else -v for v, b in enumerate(bits, 1)) for bits in product((0, 1), repeat=3))
    lift = compile_formula(old)
    received = print_rows(reprinted_clauses(lift), 2*lift.fibers, decorated, 1954+decorated)
    recovered = ShortWordOldFormula.from_print(received)
    assert recovered.orders is not None
    code = recovered.least_code()
    assert canonical(code) == canonical(old) and not consistent_clause_parities(code)
    return len(lift.occurrences[0]), len(lift.hubs[0]), len(lift.base)*16*(25 if decorated else 19)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--native', choices=('bare', 'decorated'))
    parser.add_argument('--receive', choices=('bare', 'decorated'))
    args = parser.parse_args()
    if args.native:
        print('Exact literal rows and final site:', verify_literal(args.native == 'decorated'), flush=True)
    elif args.receive:
        print('Recovered input from occupied, total reference sites and scrambled clauses:',
              verify_decoder(args.receive == 'decorated'), flush=True)
    else:
        print('Affine local mask checks:', verify_masks(), flush=True)
        print('Arithmetic MGG incidence and translation checks:', verify_sides(), flush=True)
        print('Numbered lift and private checks:', verify_numbering(), flush=True)
        print('First literal exact Hamming-weight controls on both printers:', verify_anchor(), flush=True)
        print('Protected two-sheet native transports:', full_native(compile_formula), flush=True)
