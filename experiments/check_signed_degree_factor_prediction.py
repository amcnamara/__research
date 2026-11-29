"""Compare factor deficiency, raw witnesses, signed prisms, exact covers and padded bits."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random

from average_and_pointwise_projective_support import registered_prime
from check_average_and_pointwise_projective_support import prism
from check_input_pivots_for_projective_witness_tensors import forbid, literal_test, scramble
from cographic_local_normals import maximum_matching
from counting_witnesses_from_prime_field_scores import padding_score
from input_pivots_for_projective_witness_tensors import signed_quotient
from signed_degree_factor_prediction import (
    UnsupportedPackets, degree_core_word, degree_factor, packet_graph, padded_degree_word,
    parity_environment, parity_minimum, predict_signed_degree_bit, signed_degree_list,
)
from source_affine_word_search import affine_closure, dual_holes, greedy_basis
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def check_matchings():
    tested = 0
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            graph = [[] for _ in range(n)]
            for i, (a, b) in enumerate(pairs):
                if mask >> i & 1:
                    graph[a].append(b)
                    graph[b].append(a)

            @lru_cache(None)
            def optimal(live):
                if not live:
                    return 0
                bit = live & -live
                v = bit.bit_length()-1
                rest = live ^ bit
                return max([optimal(rest)] + [1+optimal(rest ^ (1 << w))
                           for w in graph[v] if rest >> w & 1])

            mates = maximum_matching(graph)
            assert all(w == -1 or (w in graph[v] and mates[w] == v) for v, w in enumerate(mates))
            assert n-mates.count(-1) == 2*optimal((1 << n)-1)
            tested += 1
    return tested


def degrees_of(n, edges, selected):
    result = [0]*n
    for e in selected:
        for v in edges[e]:
            result[v] += 1
    return result


def check_factors(rng):
    cases = []
    star = [(0, 1), (0, 2), (0, 3)]
    all_lists = [tuple(i for i in range(4) if key >> i & 1)
                 for key in range(1, 16) if key != 9]
    for center in all_lists:
        cases.extend((star, (center, *leaves))
                     for leaves in product(((0,), (1,), (0, 1)), repeat=3))
    # The empty star is optimal for its first parity environment but has a strict escape.
    assert parity_minimum(star, [(0, 0)]+[(1, 1)]*3)[0] == 3
    assert parity_minimum(star, [(1, 1)]*4)[0] == 2
    assert degree_factor(star, [(0, 1, 3)]+[(1,)]*3) == {0, 1, 2}
    for _ in range(420):
        n = rng.randrange(2, 9)
        pairs = list(combinations(range(n), 2))
        rng.shuffle(pairs)
        edges, degrees = [], [0]*n
        for v, w in pairs:
            if max(degrees[v], degrees[w]) < 3 and rng.random() < 0.58:
                edges.append((v, w))
                degrees[v] += 1
                degrees[w] += 1
        lists = [rng.choice([s for s in all_lists if max(s) <= d]) for d in degrees]
        cases.append((edges, lists))
    for edges, lists in cases:
        n = len(lists)
        all_degrees = [degrees_of(n, edges, [e for e in range(len(edges)) if mask >> e & 1])
                       for mask in range(1 << len(edges))]
        exists = any(all(d in allowed for d, allowed in zip(ds, lists)) for ds in all_degrees)
        result = degree_factor(edges, lists)
        assert (result is not None) == exists
        if exists:
            assert all(d in allowed for d, allowed in zip(degrees_of(n, edges, result), lists))
        bounds = [parity_environment(s, d) for s, d in zip(lists, rng.choice(all_degrees))]
        def deficiency(ds):
            return sum(min(abs(k-i) for i in range(a, b+1, 2)) for k, (a, b) in zip(ds, bounds))
        minimum, chosen = parity_minimum(edges, bounds)
        assert minimum == min(map(deficiency, all_degrees)) == deficiency(degrees_of(n, edges, chosen))
    return len(cases)


def packet(scope, degrees, flip=0):
    return [forbid(scope, bad) for bad in range(1 << len(scope))
            if (bad ^ flip).bit_count() not in degrees]


def signed_controls(rng):
    normalized = 0
    for size in (1, 2, 3):
        scope = tuple(range(1, size+1))
        words = list(product((0, 1), repeat=size))
        supports = set()
        for flip in words:
            for flags in range(1 << (size+1)):
                supports.add(frozenset(w for w in words
                             if flags >> sum(a ^ b for a, b in zip(w, flip)) & 1))
        for mask in range(1, 1 << len(words)):
            allowed = {w for i, w in enumerate(words) if mask >> i & 1}
            try:
                flip, ds = signed_degree_list(scope, set(words)-allowed)
            except UnsupportedPackets:
                assert frozenset(allowed) not in supports
            else:
                assert set(w for w in words if sum(a ^ b for a, b in zip(w, flip)) in ds) == allowed
                normalized += 1
    scopes = [(1, 2, 3), (1, 4, 5), (2, 4, 6), (3, 5, 6)]
    tests = []
    for _ in range(220):
        local = rng.choice([scopes, [(1, 2, 3), (1, 2, 4)]])
        rows = []
        for s in local:
            flags = rng.choice([i for i in range(1, 16) if i != 9])
            ds = [i for i in range(4) if flags >> i & 1]
            rows += packet(s, ds, rng.randrange(8))
        tests.append((rows, max(max(s) for s in local)))
    tests.append((packet((1, 2, 3), (0, 3), 1)+packet((1, 4, 5), (0, 3), 4), 5))
    tests.append((packet((1, 2, 3), (0, 3))+packet((1, 2, 4), (0, 3), 1), 4))
    tests.extend((packet((1, 2, 3), (0, 3), i)+packet((2, 3, 4), (1,), j), 4)
                 for i, j in product(range(8), repeat=2))
    for rows, n in tests:
        names = range(1, n+1)
        assert all(len(row) == 3 for row in rows)
        word = degree_core_word(rows, names)
        feasible = any(literal_test(rows, dict(zip(names, bits))) for bits in product((0, 1), repeat=n))
        assert (word is not None) == feasible and (word is None or literal_test(rows, word))
    return normalized, len(tests)


def affine_dimensions(rows, names):
    mapping, packets = signed_quotient(rows, names)
    roots = sorted({r for r, _ in mapping.values()}-{0})
    index = {v: 1 << i for i, v in enumerate(roots)}
    clauses = [(sum(index[v] for v in scope), sum(index[v] for v, bit in zip(scope, bad) if bit))
               for scope, forbidden in packets.items() for bad in forbidden]
    chart = affine_closure(clauses, len(roots))
    holes = dual_holes(clauses, chart)
    return len(chart[1]), len(greedy_basis(holes)), len(holes)


def prism_controls(rng):
    receipts = []
    for h in (8, 10, 16, 24):
        edges, _ = prism(h)
        two = {1, 5}
        scopes = [tuple(i+1 for i, pair in enumerate(edges) if v in pair) for v in range(2*h)]
        for impossible in (False, True):
            rows = [r for v, scope in enumerate(scopes)
                    for r in packet(scope, (2,) if impossible and v in two else (1,))]
            printed, n, join = bounded_occurrence_core(rows, len(edges))
            assert n == 129*h-3 and len(printed) == 274*h-8
            degree = Counter(abs(i) for r in printed for i in r)
            assert max(degree.values()) <= 8 and degree[join] < 8
            names = range(1, n+1)
            signed, labels, _, _ = scramble(printed, names, {v: (1, 1) for v in names}, rng)
            order = sorted(labels.values())
            word = degree_core_word(signed, order)
            assert (word is None) == impossible
            if word is not None:
                assert len(word) == n and literal_test(signed, word)
            assert affine_dimensions(signed, order) == (h+1, h+1, 2*h)
            _, tables = signed_quotient(rows, range(1, len(edges)+1), project_ternary=False)
            graph, lists, _ = packet_graph(tables)
            assert len(graph) == len(set(tuple(sorted(e)) for e in graph)) == 6*h
            assert lists[2*h:].count((1,)) == (6 if impossible else 0)
        receipts.append((h, n, h+1))
    return receipts


def exact_cover_controls():
    templates = list(combinations(range(6), 3))
    counts = Counter()
    for sets in combinations(templates, 6):
        if any(sum(i in s for s in sets) != 3 for i in range(6)):
            continue
        from_sets = sum(set(a).isdisjoint(b) for a, b in combinations(sets, 2))
        choices = [[j for j, s in enumerate(sets) if i in s] for i in range(6)]
        from_elements = sum(all(k == 3 for k in Counter(ids).values()) for ids in product(*choices))
        assert from_sets == from_elements
        counts[from_sets] += 1
    for seed, yes in [((0, 1, 2), True), ((0, 1, 3), False)]:
        sets = [tuple((v+i) % 6 for v in seed) for i in range(6)]
        by_element = [[3*j+k+1 for j, s in enumerate(sets) for k, v in enumerate(s) if v == i]
                      for i in range(6)]
        rows = [r for j in range(6) for r in packet((3*j+1, 3*j+2, 3*j+3), (0, 3))]
        rows += [r for scope in by_element for r in packet(scope, (1,))]
        assert any(set(a).isdisjoint(b) for a, b in combinations(sets, 2)) == yes
        printed, n, _ = bounded_occurrence_core(rows, 18)
        assert (n, len(printed)) == (141*6-3, 299*6-8)
        names = range(1, n+1)
        mapping, tables = signed_quotient(printed, names, project_ternary=False)
        graph, lists, _ = packet_graph(tables)
        assert len(graph) == 36 and Counter(lists[:12]) == {(0, 3): 6, (1,): 6}
        try:
            degree_core_word(printed, names)
        except UnsupportedPackets:
            pass
        else:
            raise AssertionError("a mixed gap-two packet escaped the promise gate")
        covers = 0
        for ids in combinations(range(6), 2):
            value = {3*j+k+1: int(j in ids) for j in range(6) for k in range(3)}
            roots = {0: 0}
            for source, copies in zip(rows, printed):
                for lit, clone in zip(source, copies):
                    root, flip = mapping[abs(clone)]
                    bit = value[abs(lit)] ^ flip
                    assert roots.setdefault(root, bit) == bit
            word = {v: roots[root] ^ flip for v, (root, flip) in mapping.items()}
            assert literal_test(printed, word) == literal_test(rows, value)
            covers += literal_test(printed, word)
        assert bool(covers) == yes
    return sorted(counts.items())


def padded_controls(rng):
    examples = [(packet((1, 2, 3), (1,)), 3, 1, True),
                ([forbid((1, 2, 3 if i & 1 else 4), i) for i in range(8)], 4, 3, False)]
    results = []
    for core, n, join, expected in examples:
        total, prime = (n+16)**3, registered_prime(n)
        names = range(1, total+1)
        printed = ternary_padded_formula(core, n, total, join)
        signed, labels, _, signs = scramble(printed, names, {v: (1, 1) for v in names}, rng)
        word = padded_degree_word(signed, list(labels.values()))
        assert (word is not None) == expected
        assert predict_signed_degree_bit(signed, labels.values()) == expected
        if word is not None:
            assert set(word) == set(labels.values()) and literal_test(signed, word)
        valid = [w for w in product((0, 1), repeat=n) if literal_test(core, dict(zip(names, w)))]
        agreement = 0
        for _ in range(32):
            received = {labels[v]: (1, t) if t < prime else (0, 1)
                        for v, t in zip(names, (rng.randrange(prime+1) for v in names))}
            u = [received[labels[v]][::signs[v]] for v in names]
            scalar = sum(prod(u[i][b] for i, b in enumerate(w)) for w in valid)
            agreement += bool(scalar*padding_score(prime, u[n:]) % prime) == expected
        results.append((total, prime, agreement))
    outside = ternary_padded_formula([forbid((1, 2, 3), i) for i in (0, 3)], 3, 19**3, 1)
    names = range(1, 19**3+1)
    try:
        padded_degree_word(outside, names)
    except UnsupportedPackets:
        assert not predict_signed_degree_bit(outside, names)
    else:
        raise AssertionError("two forbidden corners at distance two lack a signed degree list")
    return results


if __name__ == "__main__":
    rng = Random(20261129)
    print("maximum matchings", check_matchings())
    print("factor and parity optima", check_factors(rng))
    print("normalized tables and signed witness checks", signed_controls(rng))
    print("prism length, compiled sites, residual rank", prism_controls(rng))
    print("six-element exact covers by multiplicity", exact_cover_controls())
    print("padded sites, prime, agreements out of 32", padded_controls(rng))
