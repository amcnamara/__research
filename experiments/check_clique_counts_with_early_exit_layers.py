"""Independent truth-table, tag, and canonical-lift checks on multipartite graphs."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
from random import Random

from clique_counts_with_early_exit_layers import (
    direct_pairs_program, fair_tagged_clique_count, fair_tagged_program, tagged_clique_count,
    majority_clique_program, tagged_clique_program, weight_coefficient,
)
from multilinear_lifts_of_two_state_decisions import decision, early_exit_lift


def edge_universe(parts):
    return [(i, v, j, w) for i, j in combinations(range(len(parts)), 2)
            for v, w in product(range(parts[i]), range(parts[j]))]


def genuine(parts, edges, vertices):
    return all((i, vertices[i], j, vertices[j]) in edges
               for i, j in combinations(range(len(parts)), 2))


@cache
def cube(sites):
    """Bitset index w always denotes the named Boolean word w."""
    total = (1 << (1 << sites))-1
    bits = [(total//((1 << (1 << i))+1)) << (1 << i) for i in range(sites)]
    by_weight = [1]
    for i in range(sites):
        shifted = [0] + [b << (1 << i) for b in by_weight]
        by_weight = [a | b for a, b in zip(by_weight+[0], shifted)]
    return total, bits, by_weight


def simulate(sites, program, start):
    total, bits, weights = cube(sites)
    live = [0, 0]
    live[start] = total
    accepted = exits = peak = 0
    for layer in program:
        assert len(layer) == 2
        nxt = [0, 0, 0, 0]
        for states, (i, lo, hi) in zip(live, layer):
            assert 0 <= i < sites and 0 <= lo < 4 and 0 <= hi < 4
            nxt[lo] |= states & (total ^ bits[i])
            nxt[hi] |= states & bits[i]
        live = nxt[:2]
        peak = max(peak, sum(bool(x) for x in live))
        accepted |= nxt[3]
        exits += any(max(lo, hi) >= 2 for _, lo, hi in layer)
    accepted |= live[1]
    return accepted, [(w & accepted).bit_count() for w in weights], exits, peak


def marked_groups(parts):
    index = 0
    groups = []
    for i, size in enumerate(parts):
        group = []
        for v, mask, answer in product(range(size), range(1 << i),
                                       range(2 if 0 < i < len(parts)-1 else 1)):
            group.append((v, mask, answer, index))
            index += 1
        groups.append(group)
    return groups


def tag_controls(parts, edges, exhaustive_cube):
    sites, program, start = tagged_clique_program(parts, edges)
    groups = marked_groups(parts)
    assert sum(map(len, groups)) == sites
    k = len(parts)
    exits = sum(any(max(lo, hi) >= 2 for _, lo, hi in layer) for layer in program)
    assert exits <= k-1 and all(len(layer) == 2 for layer in program)
    accepting = {}
    tags = 0
    for choice in product(*groups):
        vertices, masks, answers, indices = zip(*choice)
        row_parity = [sum((masks[j] >> i & 1) and
                          (i, vertices[i], j, vertices[j]) not in edges
                          for j in range(i+1, k)) % 2 for i in range(k-1)]
        expected = (tuple(row_parity[1:]) == answers[1:-1] and
                    row_parity[0] == sum(answers[1:-1]) % 2)
        word = sum(1 << i for i in indices)
        observed = decision(sites, program, word, start)
        assert observed == expected
        accepting[vertices] = accepting.get(vertices, 0)+observed
        tags += 1
    m = comb(k, 2)
    for vertices, count in accepting.items():
        assert count == (1 << (m-1))*(1+genuine(parts, edges, vertices))
    if exhaustive_cube:
        actual, coefficients, ex, peak = simulate(sites, program, start)
        assert ex == exits and peak <= 2 and coefficients[k] == sum(accepting.values())
        total, bits, _ = cube(sites)
        for group in groups:
            empty = total
            for _, _, _, i in group:
                empty &= ~bits[i]
            assert not actual & empty
    return tags, exits


def direct_controls(parts, edges):
    sites, program, start = direct_pairs_program(parts, edges)
    k = len(parts)
    assert sites == sum(parts)
    actual, coefficients, exits, peak = simulate(sites, program, start)
    assert peak <= 2 and exits <= k+comb(k, 2)
    expected = 0
    for vs in product(*(range(s) for s in parts)):
        word = sum(1 << (sum(parts[:i])+v) for i, v in enumerate(vs))
        if genuine(parts, edges, vs):
            expected |= 1 << word
    assert actual & cube(sites)[2][k] == expected
    return coefficients[k], exits


def diagonal(histogram, x):
    n = len(histogram)-1
    return sum(c*x**i*(1-x)**(n-i) for i, c in enumerate(histogram))


def coefficient_controls():
    rng = Random(784)
    calls = 0
    for n in range(1, 18):
        for a in ([comb(n, i) for i in range(n+1)],
                  [rng.randrange(comb(n, i)+1) for i in range(n+1)],
                  [1]+[0]*n):
            for k in range(n+1):
                seen = []

                def evaluate(x):
                    seen.append(x)
                    return diagonal(a, F(x))

                assert weight_coefficient(n, k, evaluate) == a[k] and len(seen) == 1
                calls += 1
    return calls


def end_to_end(parts, edges, compile_lift):
    k = len(parts)
    expected = sum(genuine(parts, edges, vs) for vs in product(*(range(s) for s in parts)))
    calls = nodes = off_cube = 0

    def evaluate(sites, program, start, point):
        nonlocal calls, nodes, off_cube
        calls += 1
        x = F(point)
        _, hist, _, _ = simulate(sites, program, start)
        if compile_lift:
            circuit, output = early_exit_lift(sites, program, start)
            nodes = len(circuit.nodes)
            for probe in (F(-2), F(3, 2), F(1, 3)):
                assert circuit.evaluate(output, (probe,)*sites) == diagonal(hist, probe)
                off_cube += 1
            at_point = circuit.evaluate(output, (x,)*sites)
            assert at_point == diagonal(hist, x)
            off_cube += 1
            return at_point
        return diagonal(hist, x)

    assert tagged_clique_count(parts, edges, evaluate) == expected and calls == 1
    return calls, nodes, off_cube


def fair_case(parts, edges, compile_lift):
    sites, program, start, D = fair_tagged_program(parts, edges)
    k, m = len(parts), comb(len(parts), 2)
    assert sites == 2*D+2*k-1
    assert all(len(layer) == 2 for layer in program)
    assert sum(any(max(lo, hi) >= 2 for _, lo, hi in layer) for layer in program) == 2*k-1
    groups = []
    at = 0
    for i, size in enumerate(parts):
        group = [(v, mask, at+v*(1 << i)+mask) for v, mask in product(range(size), range(1 << i))]
        groups.append(group)
        at += len(group)
    assert at == D
    total, bits, _ = cube(D+2*k-1)  # All tags and explicit reports, selectors held fixed.
    report_parity = 0
    for j in range(D, D+2*k-1):
        report_parity ^= bits[j]

    def scan(fixed):
        masks = [total if fixed >> i & 1 else 0 for i in range(D)] + bits
        live = [0, 0]
        live[start] = total
        accepted = 0
        for layer in program:
            nxt = [0, 0, 0, 0]
            for current, (site, lo, hi) in zip(live, layer):
                nxt[lo] |= current & (total ^ masks[site])
                nxt[hi] |= current & masks[site]
            live = nxt[:2]
            accepted |= nxt[3]
        return accepted | live[1]

    even = odd_count = cases = multiple = 0
    for word in range(1 << D):
        active = [[(v, mask, j) for v, mask, j in group if word >> j & 1] for group in groups]
        good = total if all(active) else 0
        sign = 0
        odd = report_parity
        if good:
            for i, selected in enumerate(active):
                vertex, _, first = selected[0]
                last = selected[-1][2]
                r = sum((mask >> i & 1) and (i, vertex, j, w) not in edges
                        for j in range(i+1, k) for w, mask, _ in active[j]) % 2
                sign ^= r
                first_bits = bits[first] ^ (total if r else 0)
                good &= total ^ (first_bits ^ bits[D+2*i])
                if i+1 < k:
                    good &= total ^ (bits[last] ^ bits[D+2*i+1])
                else:
                    odd ^= bits[last]
        found_even = scan(word)
        assert found_even == good & (total ^ odd)
        cases += 1 << (D+2*k-1)
        E = found_even.bit_count()
        O = (good & odd).bit_count()
        if good:
            assert E+O == 1 << D
            if word.bit_count() == k:
                assert E-O == (-1)**sign * (1 << D)
            else:
                assert E == O  # Cancellation on this specific multiply selected word.
                multiple += 1
        even += E
        odd_count += O
    expected = sum(genuine(parts, edges, vs) for vs in product(*(range(s) for s in parts)))
    assert even-odd_count == (1 << (D+m))*expected
    assert even+odd_count == (1 << D)*prod((1 << len(group))-1 for group in groups)
    assert cases == 1 << sites
    fair_mass = F(even, 1 << sites)
    if compile_lift:
        circuit, out = early_exit_lift(sites, program, start)
        assert circuit.evaluate(out, (F(1, 2),)*sites) == fair_mass
        # On this miniature only, enumerate all Boolean inputs as an additional check.
        assert sum(simulate(sites, program, start)[1]) == even
    calls = []

    def evaluate(n, layers, starting_state, point):
        assert (n, layers, starting_state) == (sites, program, start)
        calls.append(point)
        return fair_mass

    assert fair_tagged_clique_count(parts, edges, evaluate) == expected
    assert calls == [F(1, 2)]
    return cases, multiple, sites, even


def main():
    graphs = tags = direct_words = full_tag_words = evaluations = off_cube = 0
    max_exits = [0, 0]
    max_nodes = 0
    for parts in ((2, 3), (1, 2, 1), (1, 1, 1, 1), (2, 1, 3)):
        universe = edge_universe(parts)
        all_masks = range(1 << len(universe))
        if len(universe) > 6:
            all_masks = (0, 1, 123, 575, 1609, (1 << len(universe))-1)
        for g in all_masks:
            edges = {e for i, e in enumerate(universe) if g >> i & 1}
            n, layer_count = direct_controls(parts, edges)
            assert n <= prod(parts)
            direct_words += 1 << sum(parts)
            full = len(parts) < 4 or g in (0, 29, 63)
            t, tagged_exits = tag_controls(parts, edges, full)
            if full:
                full_tag_words += 1 << sum(map(len, marked_groups(parts)))
            max_exits = [max(max_exits[0], layer_count), max(max_exits[1], tagged_exits)]
            if g in (0, 1, 7, 29, len(universe), (1 << len(universe))-1):
                compile_lift = ((parts == (2, 3) and g in (0, 7))
                                or (parts == (1, 2, 1) and g == 7)
                                or (parts == (1, 1, 1, 1) and g == 29))
                e, nodes, extra = end_to_end(parts, edges, compile_lift)
                evaluations += e
                max_nodes = max(max_nodes, nodes)
                off_cube += extra
            graphs += 1
            tags += t
    print("graphs, direct Boolean words, one-hot tag choices, complete tagged Boolean words",
          graphs, direct_words, tags, full_tag_words)
    print("max direct/tagged exit layers, single-call clique counts, compiled off-cube values, max gates",
          *max_exits, evaluations, off_cube, max_nodes)
    print("single-call Hamming coefficients", coefficient_controls())
    totals = []
    for parts, mask, compile_lift in (((1, 1), 0, True), ((1, 1), 1, True),
                                      ((1, 2), 1, False), ((1, 1, 1), 5, False),
                                      ((1, 1, 1), 7, True), ((1, 2, 1), 31, False)):
        edges = {e for i, e in enumerate(edge_universe(parts)) if mask >> i & 1}
        totals.append(fair_case(parts, edges, compile_lift))
    print("fixed-fair scored input comparisons, individually canceled selector words",
          sum(t[0] for t in totals), sum(t[1] for t in totals))
    print("fixed-fair (sites, numerator) from the actual programs", [t[2:] for t in totals])
    majorities = []
    for parts, keep in (((1, 1), 0), ((1, 1), 1), ((1, 2), 3),
                        ((1, 1, 1), 6), ((1, 1, 1), 7)):
        edges = {e for j, e in enumerate(edge_universe(parts)) if keep >> j & 1}
        n, program, start = majority_clique_program(parts, edges)
        k = len(parts)
        expected = sum(genuine(parts, edges, v) for v in product(*(range(s) for s in parts)))
        selectors = sum(size << i for i, size in enumerate(parts))
        accepted, _, exits, _ = simulate(n, program, start)
        excess = accepted.bit_count() - (1 << (n-1))
        assert excess == expected << (selectors+comb(k, 2)) and exits == 2*k-1
        majorities.append((n, excess))
    print("shared fair-bit threshold controls (sites, excess over half)", majorities)


if __name__ == "__main__":
    main()
