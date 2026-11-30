"""Test exact signed deletions, both bank-completion outcomes and actual numbered words."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_one_hidden_clone_class_after_physical_sat_cycles import socket_input
from check_rank_priced_quartet_fits_on_expanding_sat_packets import check_full
from check_selecting_native_sat_words_with_hidden_replication import print_permuted
from choosing_pivot_polarities_before_exterior_pairs import forest_word
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows
from signed_group_feedback_sets_on_numbered_sat_banks import (
    BankCompletion, balanced_coordinates, complete_balanced_remainder, literal_pair,
    minimum_balancing_set, opposition_graph, received_feedback_pair,
)


def check_graphs(stats):
    sites = tuple(range(1, 5))
    edges = tuple(combinations(sites, 2))
    colors = tuple(product((0, 1, None), repeat=4))
    for labels in product(range(4), repeat=len(edges)):
        pairs = [(u, v if diff else -v) for (u, v), mask in zip(edges, labels)
                 for diff in (0, 1) if mask >> diff & 1]
        graph = opposition_graph(pairs)
        graph.update((v, ()) for v in sites if v not in graph)
        best = min(bits.count(None) for bits in colors
                   if all(bits[u-1] is None or bits[abs(v)-1] is None
                          or (bits[u-1] ^ bits[abs(v)-1]) == (v > 0) for u, v in pairs))
        for cap in range(4):
            found = minimum_balancing_set(graph, cap)
            assert (found is None) == (cap < best)
            if found is not None:
                assert len(found) == best
                assert balanced_coordinates(graph, set(sites) - found) is not None
            stats["finite signed graph decisions"] += 1


def brute_fixed(rows, removed, word):
    touched_failures = {}
    for p, a, b in rows:
        if (word[abs(a)] ^ word[abs(b)]) == (1 ^ (a < 0) ^ (b < 0)):
            continue
        if not removed.intersection((abs(a), abs(b))):
            return False
        mask = touched_failures.get(abs(p), 0) | 1 << (p < 0)
        if mask == 3:
            return False
        touched_failures[abs(p)] = mask
    return True


def check_fixed_solver(stats):
    rng = Random(20261130)
    for _ in range(320):
        rows = []
        for _ in range(rng.randrange(5, 22)):
            u, v = rng.sample(range(1, 7), 2)
            rows.append((rng.choice((-9, -8, -7, 7, 8, 9)), rng.choice((u, -u)), v))
        graph = opposition_graph((a, b) for _, a, b in rows)
        sites = sorted(graph)
        words = [dict(zip(sites, vals)) for vals in product((0, 1), repeat=len(sites))]
        minimal = minimum_balancing_set(graph, len(sites))
        for removed in (minimal, frozenset(sites),
                        minimal | {v for v in sites if rng.randrange(2)}):
            exact = any(brute_fixed(rows, removed, x) for x in words)
            result = complete_balanced_remainder(rows, graph, removed)
            assert (result.exterior is not None) == exact
            if exact:
                assert brute_fixed(rows, removed, result.exterior)
                for p, a, b in rows:
                    assert (result.pivots[abs(p)] != (p < 0) or
                            result.exterior[abs(a)] ^ result.exterior[abs(b)] ==
                            (1 ^ (a < 0) ^ (b < 0)))
            stats["fixed remainders compared to all exterior words"] += 1
            stats["two-bank remainders, feasible" if exact else "two-bank remainders, infeasible"] += bool(result.touched_both)


def padded_banks(specials):
    fresh = 1 + max(abs(v) for bank in specials for side in bank for pair in side for v in pair)
    frames = []
    for banks in specials:
        terms = []
        for side in banks:
            pairs = list(side)
            while len(pairs) < 15:
                pairs.append((fresh, fresh+1))
                fresh += 2
            terms.extend(v for pair in pairs for v in pair)
        assert len(terms) == len(set(map(abs, terms))) == 60
        frames.append((len(frames), tuple(terms)))
    return tuple(ordinary_rows(frames))


def two_triangles(split):
    triangles = (*combinations((1, 2, 3), 2), *combinations((4, 5, 6), 2))
    rows = list(padded_banks([([edge], []) for edge in triangles]
                             + [([(3, 7), (6, 8)], []), ([], [])]))
    if split:
        i, j = 6 * 30 + 1, 6 * 30 + 15
        p, a, b = rows[i]
        q, c, d = rows[j]
        rows[i], rows[j] = (p, c, d), (q, a, b)
    return tuple(rows)


def forced_wings(center):
    u, v = sorted({1, 2, 3} - {center})
    guards = tuple(combinations((4, 5, 6), 2))
    stars = [([edge], [g]) for edge in ((u, center), (v, center)) for g in guards]
    return padded_banks(stars + [([(u, v)], []), ([], [])])


def verify_words(printed, rows, completion, words, stats):
    names = {abs(v) for row in printed for v in row}
    assert len(words) == 2
    for word in words:
        assert word.keys() == names and set(word.values()) <= {0, 1}
    for p, a, b in rows:
        assert words[0][abs(p)] == words[1][abs(p)] == completion.pivots[abs(p)]
        assert all(words[0][abs(v)] == 1 ^ words[1][abs(v)] for v in (a, b))
    check_full(printed, rows, words, (0, 0), stats)


def decision_controls(stats):
    expected = frozenset((3, 6))
    assert opposition_graph((a, b) for _, a, b in two_triangles(False)) == opposition_graph(
        (a, b) for _, a, b in two_triangles(True))
    for name, rows, both, feasible in (
        ("same bank", two_triangles(False), False, True),
        ("split banks", two_triangles(True), True, True),
        ("chosen center", forced_wings(3), True, False),
        ("chosen leaf", forced_wings(1), True, True),
    ):
        graph = opposition_graph((a, b) for _, a, b in rows)
        assert minimum_balancing_set(graph, 1) is None
        for decorated in (False, True):
            printed = print_permuted(rows, decorated, 458)
            completion, words = received_feedback_pair(printed, 2)
            assert completion.deleted == expected and bool(completion.touched_both) == both
            assert bool(words) == feasible
            if words:
                verify_words(printed, rows, completion, words, stats)
            if name in ("split banks", "chosen center"):
                other = complete_balanced_remainder(rows, graph, {1, 4})
                assert bool(other.touched_both) == (name == "chosen center")
                verify_words(printed, rows, other, literal_pair(printed, rows, decorated, other), stats)
            print(name, decorated, sorted(completion.deleted), len(completion.touched_both),
                  "returned words", len(words), flush=True)


def real_socket(stats):
    rows, _ = socket_input()
    for decorated in (False, True):
        printed = print_permuted(rows, decorated, 745)
        assert received_feedback_pair(printed, 3) == (None, ())
        result, words = received_feedback_pair(printed, 4)
        assert result.deleted == frozenset(range(504, 508)) and result.touched_both == ()
        verify_words(printed, rows, result, words, stats)
        print("received physical socket", decorated, len(printed), sorted(result.deleted),
              "pivots", len(result.pivots), "positive bits", sum(result.pivots.values()), flush=True)


def clique_banks(n, k, edges):
    """One unbalanced exterior cycle per color, one mixed-bank star per forbidden pair."""
    stars = []
    for i in range(k):
        ring = tuple(range(i*n+1, (i+1)*n+1))
        for u, v in zip(ring, ring[1:]+ring[:1]):
            signed_v = -v if v == ring[0] and n % 2 == 0 else v
            stars.append(([(u, signed_v)], []))
    fresh = n*k+1
    for i, j in combinations(range(k), 2):
        for a, b in product(range(n), repeat=2):
            if tuple(sorted((a, b))) not in edges:
                stars.append(([(i*n+a+1, fresh)], [(j*n+b+1, fresh+1)]))
                fresh += 2
    if len(stars) % 2:
        stars.append(([], []))
    return padded_banks(stars)


def check_safe_existence(stats):
    n = 4
    possible = tuple(combinations(range(n), 2))
    for mask in range(1 << len(possible)):
        edges = {edge for j, edge in enumerate(possible) if mask >> j & 1}
        for k in (2, 3):
            rows = clique_banks(n, k, edges)
            graph = opposition_graph((a, b) for _, a, b in rows)
            assert len(minimum_balancing_set(graph, k)) == k
            # Read possible conflicting selections directly from the actual banks.
            sides = {}
            for p, a, b in rows:
                sides.setdefault(p, set()).update(v for v in (abs(a), abs(b)) if v <= n*k)
            safe_count = 0
            for choice in product(range(n), repeat=k):
                deleted = {i*n+a+1 for i, a in enumerate(choice)}
                safe = all(not sides[p].intersection(deleted) or not sides[-p].intersection(deleted)
                           for p in sides if p > 0)
                is_clique = all(tuple(sorted((a, b))) in edges for a, b in combinations(choice, 2))
                assert safe == is_clique
                safe_count += int(safe)
                stats["safe-set and clique comparisons"] += 1
            if k == 3 and mask in (0, 63):
                assert bool(safe_count) == bool(mask)
                # Every cycle edge is in a positive bank; the negative banks consist
                # only of fresh pairs or an original site paired with a private leaf.
                exterior = dict.fromkeys(graph, 0) | forest_word((a, b) for p, a, b in rows if p < 0)
                completion = BankCompletion(frozenset(), (), exterior, {abs(p): 1 for p, _, _ in rows})
                for decorated in (False, True):
                    printed = print_permuted(rows, decorated, 97)
                    verify_words(printed, rows, completion, literal_pair(printed, rows, decorated, completion), stats)


def main():
    stats = Counter()
    check_graphs(stats)
    check_fixed_solver(stats)
    decision_controls(stats)
    check_safe_existence(stats)
    real_socket(stats)
    print(dict(stats), flush=True)


if __name__ == "__main__":
    main()
