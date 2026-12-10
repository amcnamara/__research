"""Price blind saturation and true installation over the same fixed public graphs."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
from random import Random

from check_bracketing_matching_and_hall_words_on_positive_permissions import present_cross
from check_hall_words_from_a_public_library_of_matching_guesses import edges
from check_named_hall_cliques_on_positive_cross_permissions import read
from check_named_hall_cuts_with_one_unmatched_pair import full_matchings, legal
from check_paid_clique_prefixes_and_original_permission_words import loss, permission_graph
from check_shared_negations_on_matching_products import pack
from check_unlocated_hall_words_on_public_square_supports import rectangle, references
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from hall_words_from_a_public_library_of_matching_guesses import library_cut
from naming_hall_cuts_with_one_unmatched_pair import zero_gated_native
from planar_reference_matchings_for_a_named_hall_word import planar_cut
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput


def rectangle_classes(n):
    return [[rectangle(n, rows, cols)
             for rows in combinations(range(n), k + 1)
             for cols in combinations(range(n), n - k)]
            for k in range(n)]


def subset_unions(values, bits):
    """OR all seed menus whose graphs are contained in this host."""
    for i in range(bits):
        step = 1 << i
        for start in range(step, len(values), 2 * step):
            for h in range(start, start + step):
                values[h] |= values[h - step]


def avoid_a_partial_matching(smaller, larger, unavailable):
    """Match the smaller side inside a complete rectangle missing a partial matching."""
    if not smaller:
        return ()
    assert len(larger) == len(smaller) + 1
    assigned = {i:j for i,j in unavailable if i in smaller and j in larger}
    unused = iter(j for j in larger if j not in assigned.values())
    for i in smaller:
        if i not in assigned:
            assigned[i] = next(unused)
    shift = dict(zip(larger, larger[1:] + larger[:1], strict=True))
    return tuple((i, shift[assigned[i]]) for i in smaller)


def covering_menus(n):
    cuts = [r for group in rectangle_classes(n) for r in group]
    near = sorted(g for g, _, _ in references(n, full_matchings(n)))
    blind = [0] * (1 << (n*n))
    installed = blind.copy()
    for i, guess in enumerate(near):
        installed[guess] = 1 << i
        blind[guess] = sum(1 << j for j, cut in enumerate(cuts) if not guess & cut)
    subset_unions(installed, n*n)
    subset_unions(blind, n*n)
    return cuts, near, blind, installed


def minimum_library(menus, target, cap):
    # By adding edges it suffices to check hosts of exactly the given size.
    representatives = {v: h for h, v in enumerate(menus) if h.bit_count() == cap and v}
    maximal = []
    for mask in sorted(representatives, key=int.bit_count, reverse=True):
        if all(mask & ~other for other in maximal):
            maximal.append(mask)

    @lru_cache(None)
    def cover(left):
        if not left:
            return ()
        first = left & -left
        return min(((representatives[m],) + cover(left & ~m) for m in maximal if m & first),
                   key=len)

    hosts = cover(target)
    remaining = target
    for h in hosts:
        remaining &= ~menus[h]
    assert remaining == 0
    return hosts


def coverage_tables(n):
    cuts, near, blind, installed = covering_menus(n)
    total = (1 << len(cuts)) - 1
    universe = (1 << (n*n)) - 1
    layers = rectangle_classes(n)
    offset = 0
    for k, group in enumerate(layers):
        layer = ((1 << len(group)) - 1) << offset
        for host, menu in enumerate(blind):
            hits = (menu & layer).bit_count()
            assert hits * comb(n, k)**2 <= len(group) * (k+1) * comb(host.bit_count(), k)
        offset += len(group)

    for host, menu in enumerate(blind):
        holes = edges(n, universe ^ host)
        rows = {i for i, _ in holes}
        columns = {j for _, j in holes}
        assert (menu == total) == (len(rows) == len(columns) == len(holes))
        if menu == total:
            for cut in cuts:
                a = tuple(i for i in range(n) if any(cut >> (i*n+j) & 1 for j in range(n)))
                b = tuple(j for j in range(n) if any(cut >> (i*n+j) & 1 for i in range(n)))
                c = tuple(i for i in range(n) if i not in a)
                d = tuple(j for j in range(n) if j not in b)
                col_pairs = avoid_a_partial_matching(d,a,[(j,i) for i,j in holes])
                row_pairs = avoid_a_partial_matching(c,b,holes)
                guess = sum(1 << (i*n+j) for i,j in row_pairs)
                guess |= sum(1 << (i*n+j) for j,i in col_pairs)
                assert guess in near and not guess & (~host | cut)
    print("All public graphs, universal blind supports, edge minimum",
          n, len(blind), blind.count(total), min(h.bit_count() for h,v in enumerate(blind)
                                                  if v == total), flush=True)

    if n == 3:
        results = []
        for cap in range(n-1, n*n+1):
            a = minimum_library(blind, total, cap)
            b = minimum_library(installed, (1 << len(near))-1, cap)
            results.append((len(a), len(b)))
        assert results == [(5,18), (2,6), (2,5), (2,3), (1,3), (1,2), (1,2), (1,1)]
        print("Minimum blind and installed catalogue by cap 2 through 9", results, flush=True)


def second_moments():
    for k in range(1,5):
        bits = k*k
        full = full_matchings(k)
        counts = [0] * (1 << bits)
        for matching in full:
            counts[matching] = 1
        for i in range(bits):
            bit = 1 << i
            for m in range(1 << bits):
                if m & bit:
                    counts[m] += counts[m ^ bit]
        for denominator in (2, 3, 5):
            # An absent edge has denominator−1 outcomes. Every full tape is equiprobable.
            by_size = [(denominator-1)**(bits-s) for s in range(bits+1)]
            weights = [by_size[m.bit_count()] for m in range(1 << bits)]
            total = denominator**bits
            first = sum(z*w for z,w in zip(counts, weights, strict=True))
            second = sum(z*z*w for z,w in zip(counts, weights, strict=True))
            p_positive = Fraction(sum(w for z,w in zip(counts, weights, strict=True) if z), total)
            ratio = sum(Fraction((denominator-1)**j, factorial(j)) for j in range(k+1))
            assert Fraction(first, total) == Fraction(factorial(k), denominator**k)
            assert Fraction(total*second, first*first) == ratio
            assert p_positive >= 1/ratio
        print("Exact permanent second moments",k,len(counts),flush=True)


def explicit_installation(n, omissions):
    """A host library with two choices on each affected row covers all near-matchings."""
    if n < 2 or not 0 <= omissions <= n * (n // 2):
        raise ValueError("row splitting requires two shores of size n and at most n floor(n/2) holes")
    half = n // 2
    rows = (omissions + half - 1) // half
    top = (1 << (n*n)) - 1
    hosts = []
    for code in range(1 << rows):
        forbidden = [(i,j) for i in range(rows) for j in range(n)
                     if (j >= half) == bool(code >> i & 1)]
        hosts.append(top ^ sum(1 << (i*n+j) for i,j in forbidden[:omissions]))
    return hosts


def installations():
    for n in range(2,7):
        near = [g for g, _, _ in references(n, full_matchings(n))]
        for forbidden in range(n * (n//2) + 1):
            hosts = explicit_installation(n, forbidden)
            assert all(h.bit_count() == n*n-forbidden for h in hosts)
            assert all(any(not g & ~h for h in hosts) for g in near)
        print("Every true near matching in explicit row-split libraries", n, len(near), flush=True)


def numbered_control():
    n = 3
    full = full_matchings(n)
    support = 238  # K3,3 minus the diagonal, a single planar six-cycle.
    near = [g for g, _, _ in references(n, full)]
    guesses = [g for g in near if not g & ~support]
    merged = library_cut(n, [edges(n,g) for g in guesses])
    previous = planar_cut(n, edges(n,support))
    assert len(guesses) == 9
    for x in range(512):
        y = 511 ^ x
        perfect = any(not p & ~x for p in full)
        if not perfect and not any(not g & ~x for g in near):
            continue
        v = merged.circuit.evaluate([y >> i & 1 for i in range(9)], 1)
        w = read([a for a,_ in merged.vertices], v, 0)
        if perfect:
            assert w == 0
        else:
            assert legal(n, y, w)
    assert all(not (x & support) for x in (17,273))
    assert sum(not any(not p & ~(17 | g) for p in full) for g in guesses) == 7
    assert any(not p & ~(17 | support) for p in full)
    assert 494 not in [r for group in rectangle_classes(n) for r in group]
    for vertices in (7,8):
        target = PermissionHost(vertices,n+1)
        files = []
        original = []
        pairs = tuple(combinations(range(vertices),2))
        for x in (17,273):
            graph = tuple(int(present_cross(i,j,n,511^x)) for i,j in pairs)
            rows = [*target.clauses, *target.printed_permissions(graph)]
            Random(38507).shuffle(rows)
            if vertices % 2:
                permissions, _ = permission_graph(rows, len(pairs))
                inferred = [permissions >> i & 1 for i in range(len(pairs))]
            else:
                inferred = NumberedCliqueInput(rows).graph
            y = sum(1 << (i*n+j-n) for (i,j),enabled in zip(pairs,inferred,strict=True)
                    if i<n<=j<2*n and enabled)
            assert y == 511^x
            original.append(y)
            files.append(rows)
        def evaluate(program):
            wires = zero_gated_native(program,target)
            v = program.circuit.evaluate(pack(original,9),3)
            heads = [read([a for a,_ in program.vertices],v,k) for k in (0,1)]
            return heads,[bytearray(v[w] >> k & 1 for w in wires) for k in (0,1)]
        named, words = evaluate(merged)
        old_named, old_words = evaluate(previous)
        assert named == [60,0] and old_named == [63,63] and not any(words[1])
        counts = [loss(r, words[0]) for r in files]
        old_loss = loss(files[0], old_words[0])
        assert counts == [0,1] and old_loss > 0
        assert len(merged.circuit.inversions) == len(previous.circuit.inversions) == 2
        print("Raw host, two signs, returned names, actual and stale clause losses, old loss",
              support, vertices, len(files[0]), named, counts, old_loss, flush=True)


if __name__ == "__main__":
    for side in (2,3,4):
        coverage_tables(side)
    second_moments()
    installations()
    numbered_control()
