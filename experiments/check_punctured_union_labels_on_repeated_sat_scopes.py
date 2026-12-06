"""Check post-trim common and union evaluations on old triples with several signed clauses."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import partial
from itertools import combinations, product
from random import Random

from check_matched_last_words_on_two_scope_socket_prints import BASE, clauses_on_cover
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_reconstructed_left_questions_and_original_clauses import faces
from check_signed_sat_domains_after_support_erasure import supported_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from compact_sat_words_from_four_row_cores import FourRowSource
from identifying_left_queries_from_opposite_folded_banks import consistent
from reading_folded_sat_domains_after_support_erasing_trims import retained_relations
from reading_union_labels_on_punctured_folded_sat_scopes import large_partial_solution, overlap_numbered_word, union_patterns
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from setting_matched_sites_last_on_numbered_folded_sat import matching_last_old_word


def affine_cut_controls():
    totals = Counter()
    for size in range(3, 8):
        for allowed in combinations(range(8), size):
            full = (1 << size)-1
            masks = [sum((x >> k & 1) << i for i, x in enumerate(allowed)) for k in range(3)]
            cuts = {min(a, full ^ a) for a in masks}
            connected = all(len({(x >> i & 1, x >> j & 1) for x in allowed}) >= 3
                            for i, j in combinations(range(3), 2))
            accidental = any(min(a ^ b, full ^ a ^ b) in cuts for a, b in combinations(masks, 2))
            readable = connected and len(cuts) == 3 and 0 not in cuts and not accidental
            spans = all(len({(a & x).bit_count() % 2 for x in allowed}) == 2 for a in range(1, 8))
            assert readable == spans
            totals[size, readable] += 1
    return dict(sorted(totals.items()))


def precision_and_overlap():
    domains = []
    for a, b in product(range(8), repeat=2):
        d = sum(1 << (8*x+y) for x, y in product(range(8), repeat=2) if x != a and y != b)
        domains.append(d)
    overlaps = Counter()
    for left, right in combinations(domains, 2):
        common = (left & right).bit_count()
        assert common <= 42 < left.bit_count()-1
        canonical = (left ^ (1 << (left.bit_length()-1))) & (right ^ (1 << (right.bit_length()-1)))
        assert canonical.bit_count() <= common
        overlaps[common] += 1
    delta = F(1, 2**25)
    for u in range(4, 8):
        q, d = 5**u, 7**u
        rho = delta**2/(64*q*q*d)
        xi = q*(delta**(3**u) + 2*rho/(1-rho))
        zeta = F(2*q, 1 << (d//7))
        assert zeta < F(1, 4) and 2*q*d*(xi+2*zeta) < delta**2/2
    return dict(sorted(overlaps.items()))


def partial_solver_controls():
    rng = Random(21981)
    native = tuple(range(4))
    tested = 0
    for _ in range(96):
        edges = [(a, b, h) for a, b in combinations(native, 2) for h in (0, 1) if rng.randrange(3) == 0]
        best = [0, 0]
        for word in product((0, 1, -1, 2), repeat=4):
            removed = word.count(2)
            if removed > 1:
                continue
            if all(2 in (word[a], word[b]) or word[a] == (-1 if not h else 1)*word[b] for a, b, h in edges):
                count = 4-removed-word.count(0)
                for r in range(removed, 2):
                    best[r] = max(best[r], count)
        for r, minimum in product(range(2), range(1, 5)):
            assert large_partial_solution(native, edges, r, minimum) == (best[r] >= minimum)
            tested += 1
    return tested


def repeated_one_round():
    rules = list(clauses_on_cover(BASE))
    low, low_holes = rules[0]
    fixed = next(j for j in range(3) if len({h >> j & 1 for h in low_holes}) == 1)
    victim = low[fixed]
    sign = low_holes[0] >> fixed & 1
    high_index = next(i for i, (scope, _) in enumerate(rules[6:], 6) if victim in scope)
    high = rules[high_index][0]
    rules[high_index] = high, tuple(h for h in range(8) if h >> high.index(victim) & 1 == sign)[:3]
    assert sum(sum(1 for h in bad if h >> scope.index(victim) & 1 == sign)
               for scope, bad in rules if victim in scope) == 5
    erased_label = next(z for z in range(6) if z >> fixed & 1 != sign and z not in low_holes)
    laws = faces()
    rng = Random(602913)
    parents = {v: rng.randrange(2) for scope, _ in rules for v in scope}
    signed = defaultdict(lambda: [set(), set()])
    total_removed = 0
    scope_names = {}
    for i, (scope, holes) in enumerate(rules):
        used = sorted({x for hole in holes for arm in laws[hole][0] for a, b, _ in arm for x in (a, b)})
        ids = rng.sample(range(1000*i+1, 1000*i+999), len(used))
        names = {v: j if rng.randrange(2) else -j for v, j in zip(used, ids, strict=True)}
        scope_names[i] = names
        for j, v in enumerate(scope):
            for side in (0, 1):
                edges = set().union(*(laws[h][j][side] for h in holes))
                keep = set()
                for a, b, h in edges:
                    if i == 0 and v == victim and side == sign and h and (a-1) ^ (b-1) == 1 << erased_label:
                        total_removed += 1
                        continue
                    x, y = names[a], names[b]
                    keep.add((*sorted((abs(x), abs(y))), h ^ (x < 0) ^ (y < 0)))
                signed[v][side ^ parents[v]].update(keep)
    assert total_removed > 0
    a, b = scope_names[0][1], scope_names[0][1+(1 << erased_label)]
    marker = (*sorted((abs(a), abs(b))), 1 ^ (a < 0) ^ (b < 0))
    assert all((1, 1+(1 << erased_label), 1) in laws[hole][fixed][sign] for hole in low_holes)
    assert all(marker not in arm for arm in signed[victim])
    supports = [tuple(map(frozenset, arms)) for arms in signed.values()]
    relations, common = retained_relations(supports)
    assert Counter(map(len, common)) == {5: 6, 6: 6}
    original = recover_original(relations, common)
    old = matching_last_old_word(original.clauses)
    assert len(original.clauses) == 30 and len(old) == 18 and literal_score(original.clauses, old) == 0
    choices = original.scope_choices(old, relations)
    word = {}
    for key, (_, choices_at_scope) in zip(choices, relations, strict=True):
        word.update(choices_at_scope[key])
    return total_removed, len(word), supported_native(supports, word, frames_per_query=4)


def translated_mask_chart():
    """One four-hole triple, one one-hole triple, two copies, and four actual seven-corner domains."""
    forbidden = (0, 3, 5, 6)
    predicates = (0, 1, 2, 3, 0)
    records = [[set(), set()] for _ in predicates]
    raw_rows = 0
    exclusive = []
    for missing in forbidden:
        xs = [x for x in range(8) if x != missing]
        columns = [sum(1 << (8*x+y) for y in range(1, 8)) for x in xs]
        domain = sum(columns)
        base = sum(1 << (8*x+y) for x in xs for y in (2, 4, 6))
        named = set()

        def record(i, side, first, second):
            nonlocal raw_rows
            a, b = min(first, first ^ domain), min(second, second ^ domain)
            assert a != b
            unchanged = domain ^ first ^ second
            assert unchanged.bit_count() >= 3
            for x, y in product(xs, range(1, 8)):
                selected = (y & 1) if i == 3 else (x >> predicates[i] & 1)
                if selected == side:
                    assert not unchanged >> (8*x+y) & 1
            records[i][side].add((*sorted((a, b)), int((a != first) ^ (b != second))))
            raw_rows += 1

        for mask in range(64):
            first = base ^ sum(column for j, column in enumerate(columns) if mask >> j & 1)
            named.add(min(first, first ^ domain))
            for i in (0, 1, 2, 4):
                for x, column in zip(xs, columns, strict=True):
                    record(i, 1 ^ (x >> predicates[i] & 1), first, first ^ domain ^ column)
        # The one actual b-dictator joins the four domains at the empty mask in both banks.
        record(3, 1, 0, domain ^ base)
        record(3, 0, 0, base)
        assert len(named) == 64 and all(named.isdisjoint(prior) for prior in exclusive)
        exclusive.append(named)
    names = sorted(set.union({0}, *exclusive))
    rng = Random(30121)
    ids = rng.sample(range(1, 10001), len(names))
    frame = {v: n if rng.randrange(2) else -n for v, n in zip(names, ids, strict=True)}
    flips = [rng.randrange(2) for _ in predicates]
    local = []
    for i, arms in enumerate(records):
        shown = []
        for side in (0, 1):
            shown.append([(*sorted((abs(frame[a]), abs(frame[b]))), h ^ (frame[a] < 0) ^ (frame[b] < 0))
                          for a, b, h in arms[side ^ flips[i]]])
        local.append(shown)
    sites = set(ids)
    truth = {(tuple((x >> i & 1 if i != 3 else y) ^ g for i, g in zip(predicates, flips)), x)
             for x, y in product(range(8), range(2))}
    return sites, local, truth, predicates, flips, forbidden, raw_rows, sum(len(a) for arms in records for a in arms)


def translated_mask_components(selected):
    sites, local, truth, predicates, flips, forbidden, raw_rows, edge_count = translated_mask_chart()
    union = union_patterns(sites, local, 1, 32, 32)
    common = {bits for bits in product((0, 1), repeat=len(local))
              if consistent((e for arms, b in zip(local, bits) for e in arms[b]), sites) is not None}
    untouched = union_patterns(sites, local, 0, 32, 32)
    assert union == {bits for bits, _ in truth}
    assert common == untouched == {bits for bits, x in truth if x not in forbidden}
    x, y = selected
    key = tuple((x >> i & 1 if i != 3 else y) ^ g for i, g in zip(predicates, flips))
    assert key in common
    fitted = consistent((e for arms, b in zip(local, key) for e in arms[b]), sites)
    return (len(sites), raw_rows, edge_count, len(common), len(union),
            supported_native(local, fitted, frames_per_query=12, expect_blind_zero=False,
                             extra_reader=partial(overlap_numbered_word, repetitions=2)))


def full_predicate_tables():
    two_three = clauses_on_cover(BASE)
    n, relations, union, _, _ = repeated_tables(two_three)
    common = [set(words) for _, words in relations]
    original = recover_original(relations, common)
    assert len(original.clauses) == 60
    word = matching_last_old_word(original.clauses)
    assert len(word) == 2*n and literal_score(original.clauses, word) == 0
    assert len(original.scope_choices(word, relations)) == 144
    two_counts = len(relations), sum(map(len, common)), sum(map(len, union))

    # K3,3 incidences with a distinct ternary parity constraint at each four-clause core.
    four_one = [(tuple(3*i+j for j in range(3)), tuple(x for x in range(8) if x.bit_count()%2 == i%2))
                for i in range(3)]
    four_one += [(tuple(3*i+j for i in range(3)), (2*j,)) for j in range(3)]
    n, rel, z, meaning, _ = repeated_tables(four_one)
    try:
        recover_original(rel, [set(words) for _, words in rel])
    except ValueError:
        pass
    else:
        raise AssertionError("an even-parity four-corner relation supplied an extra within-triple XOR")
    source = recover_original(rel, z)
    result = FourRowSource(source.clauses).hall_word()[0]
    assert len(source.clauses) == 30 and result.loss == literal_score(source.clauses, result.word) == 0
    assert len(source.scope_choices(result.word, rel)) == 36
    mapped = {}
    for q, lit in source.bank_literals.items():
        v, flip = meaning[q]
        value = result.word[abs(lit)] ^ flip ^ (lit < 0)
        assert mapped.setdefault(v, value) == value
    old_label = sum(mapped[i] << i for i in range(3))
    return (two_counts, (len(rel), sum(len(w) for _, w in rel), sum(map(len, z)))), (old_label, mapped[n])


def main():
    print("Affine dimension and common-cut readability", affine_cut_controls(), flush=True)
    print("Actual domain overlaps and exact puncture systems", precision_and_overlap(), partial_solver_controls(),
          flush=True)
    print("Erased overlapping tokens, named masks and matching-last physical scores", repeated_one_round(), flush=True)
    tables, chosen = full_predicate_tables()
    print("Two-copy complete choice tables on the 2+3 and 4+1 sources", tables, flush=True)
    print("Received puncture, literal records, distinct bank edges, common and union", translated_mask_components(chosen),
          flush=True)


if __name__ == "__main__":
    main()
