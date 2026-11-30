"""Compare all ternary exchange tests and score signed nonlinear torus words on both printers."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
from random import Random

from check_acquired_scopewise_matchings_on_the_signed_sat_ring import check_choices, native_from_selected
from check_anonymous_parent_and_matched_words_on_consistency_rings import disguise
from check_named_one_seed_horn_certificates import record_named_words, record_signed_word
from check_one_positive_seed_and_named_horn_words import audit_parent, mapped_seed
from encoding_five_occurrence_sat_in_two_and_three_clause_scopes import encode, literal_row
from one_positive_seed_in_the_signed_sat_ring import acquire_horn_heads, parity_source_word, three_branch_parent
from ternary_edge_factors_from_signed_sat_clauses import (
    SPECIAL, SPECIAL_SHIFTS, best_factor, cube_frame, factor_network, matching_tables, signed_tables, table_word,
)


def exchange(words, dimension, *, even=False):
    for x, y in product(words, repeat=2):
        diff = [1 << k for k in range(dimension) if (x ^ y) >> k & 1]
        for a in diff:
            if not any(x ^ (a | b) in words for b in diff if a != b or not even):
                return False
    return True


def local_tables():
    direct = set()
    pairs = tuple(combinations(range(4), 2))
    for edges in range(64):
        graph = [e for i, e in enumerate(pairs) if edges >> i & 1]
        internal = set()
        for k in range(3):
            for matched in combinations(graph, k):
                ends = [v for e in matched for v in e]
                if len(ends) == len(set(ends)):
                    internal.add(sum(1 << v for v in ends))
        for twist in range(8):
            mask = 0
            for x in range(8):
                external = x ^ twist
                full = external | ((external.bit_count() % 2) << 3)
                if (15 ^ full) in internal:
                    mask |= 1 << x
            direct.add(mask)
    even = set()
    general = set()
    for mask in range(1, 256):
        allowed = {x for x in range(8) if mask >> x & 1}
        lifted = {x | ((x.bit_count() % 2) << 3) for x in allowed}
        if exchange(lifted, 4, even=True):
            even.add(mask)
        if exchange(allowed, 3):
            general.add(mask)
    assert even == direct == matching_tables().keys()
    assert general-even == SPECIAL_SHIFTS.keys()
    assert len(even) == 147 and len(general) == 155
    return len(direct), len(general-even), 255-len(general)


def all_words(tables):
    names = sorted({v for scope in tables for v in scope})
    for bits in product(range(2), repeat=len(names)):
        word = dict(zip(names, bits))
        if all(mask >> sum(word[v] << i for i, v in enumerate(scope)) & 1 for scope, mask in tables.items()):
            yield word


def small_networks():
    rng = Random(75411)
    scopes = ((1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6))
    choices = sorted(matching_tables().keys() | SPECIAL_SHIFTS.keys())
    checks = good = n_calls = 0
    for mask in choices:
        for pins in range(8):
            tables = {(1, 2, 3): mask}
            for i in range(3):
                bit = (pins >> i) & 1
                tables[(i+1, 4+2*i, 5+2*i)] = sum(1 << x for x in range(8) if x & 1 == bit)
            assert (table_word(tables) is not None) == bool(mask >> pins & 1)
            checks += 1
    for j in range(720):
        tables = {scope: rng.choice(choices if (j+i) % 3 else list(SPECIAL_SHIFTS)) for i, scope in enumerate(scopes)}
        solutions = list(all_words(tables))
        returned = table_word(tables)
        assert (returned in solutions) if solutions else returned is None
        graph = factor_network(tables)
        best, calls = best_factor(graph)
        assert (best.score == len(graph.required)) == bool(solutions)
        specials = len(graph.special)
        assert calls <= 1+specials*(specials+1)//2
        good += int(bool(solutions))
        n_calls += calls
    return checks, 720, good, n_calls


def torus_tables(side, *, bad=False):
    """A and B are the two vertex shores of a cubic torus, with variables on its edges."""
    def edge(i, j, k):
        return 1+3*((i % side)*side+(j % side))+k
    fixes = {(i, j) for i, j in product(range(side), repeat=2) if (i+j) % 2 == 0} | {(0, 1)}
    rng = Random(954934+side)
    flips = {v: rng.randrange(2) for v in range(1, 3*side**2+1)}
    tables = {}
    for i, j in product(range(side), repeat=2):
        left = tuple(edge(i, j, k) for k in range(3))
        right = (edge(i, j, 0), edge(i-1, j, 1), edge(i, j-1, 2))
        at_left = 128 if (i, j) == (0, 0) else SPECIAL
        at_right = 128 if (i, j) in fixes else sum(1 << x for x in (3, 5, 6))
        if bad and (i, j) == (0, 0):
            at_right = cube_frame(at_right, 1)
        for scope, mask in ((left, at_left), (right, at_right)):
            frame = sum(flips[v] << k for k, v in enumerate(scope))
            tables[scope] = cube_frame(mask, frame)
    return tables, len(fixes)-1


def table_rows(tables):
    return tuple(literal_row(scope, x) for scope, mask in tables.items() for x in range(8) if not (mask >> x & 1))


def torus_roots(side, good_slot, *, named=False, force=False):
    good, lower = torus_tables(side)
    bad, _ = torus_tables(side, bad=True)
    assert sum(mask.bit_count() != 4 for mask in good.values()) == len(good)
    assert {v for scope in good for v in scope} == set(range(1, 3*side*side+1))
    assert set(Counter(v for scope in good for v in scope).values()) == {2}
    network = factor_network(good)
    best, calls = best_factor(network)
    assert best.score == len(network.required) and len(best.odd) >= lower
    assert table_word(bad) is None
    positive, negative = table_rows(good), table_rows(bad)
    assert [tuple(map(abs, r)) for r in positive] == [tuple(map(abs, r)) for r in negative]
    assert {len(s) for s in signed_tables(positive)} == {3}
    try:
        parity_source_word(positive)
    except ValueError:
        pass
    else:
        raise AssertionError("the pure affine decoder accepted a nonlinear constraint")
    parent = three_branch_parent(tuple(positive if j == good_slot else negative for j in range(3)))
    audit_parent(parent)
    received, rename = disguise(encode(parent).rows, 5731+side)
    positions, layer = mapped_seed(parent, received, rename)
    root, = (j for j, r in enumerate(layer.old) if all(v > 0 for v in r))
    counts = Counter(received)
    heads, (pair, labels, switched, d), mode = acquire_horn_heads(counts)
    assert mode == "decoded ternary edge source"
    assert layer.old[root][heads[root]] == positions[good_slot]
    disagreement, raw_word = check_choices(received, pair, switched, labels)
    assert d == len(disagreement) == 0
    if force:
        for j in range(3):
            h, (p, lab, sw, failed), _ = acquire_horn_heads(counts, required_heads=(positions[j],))
            assert layer.old[root][h[root]] == positions[j]
            assert failed == len(check_choices(received, p, sw, lab)[0]) == int(j != good_slot)
    certificate = None
    if named:
        certificate = native_from_selected(received, labels, switched, score=record_named_words, draw_seed=896103)[-1]
        certificate["signed_ring"] = record_signed_word(received, raw_word)
    return (side, good_slot, len(best.odd), lower, calls, len(parent), len(received)), certificate


if __name__ == "__main__":
    print("Exact signed table classes and independently pinned networks", local_tables(), small_networks(), flush=True)
    for side, slot in ((3, 0), (3, 1), (3, 2), (5, 2)):
        stats, words = torus_roots(side, slot, named=(side, slot) == (3, 1), force=(side, slot) == (3, 1))
        print("Recovered nonlinear Horn root on cubic torus", stats, flush=True)
        if words:
            stored = json.loads(Path(__file__).with_name("nonlinear_horn_root_native_words.json").read_text())
            assert words == stored
            print("Named native scores", [(k, v["unsatisfied"], v["clauses"]) for k, v in words.items()])
