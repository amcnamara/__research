"""Audit the emitted graph-rank matching circuit with an independent permanent oracle."""

import argparse
from array import array
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import isqrt
from random import Random

from check_weight_only_inverters_before_matching_selection import bits, incidence, rows_of
from random_scores_on_paired_permanent_prints import doubled_host, matrix_target, paired_panel_layout
import graphic_nullity_gates_for_bipartite_matching_witnesses as producer


def pack_edges(n, entries):
    return sum(1 << (n * i + j) for i, j in set(entries))


def transpose(n, graph):
    return pack_edges(n, ((j, i) for bit in bits(graph)
                          for i, j in [divmod(bit.bit_length() - 1, n)]))


def matching_counts(n, graph):
    """Total permanent and the part of it using each edge, allowing arbitrary raw labels."""
    rows = rows_of(n, graph)
    full = (1 << n) - 1
    suffix = [Counter() for _ in range(n + 1)]
    suffix[n][0] = 1
    for i in reversed(range(n)):
        for used, ways in suffix[i + 1].items():
            for bit in bits(rows[i] & ~used):
                suffix[i][used | bit] += ways
    prefix = {0: 1}
    counts = [0] * (n * n)
    for i in range(n):
        following = Counter()
        for used, ways in prefix.items():
            for bit in bits(rows[i] & ~used):
                group = used | bit
                ways_after = suffix[i + 1][full ^ group]
                if ways_after:
                    following[group] += ways
                    counts[n * i + bit.bit_length() - 1] += ways * ways_after
        prefix = following
    return suffix[0][full], counts


@lru_cache(maxsize=74000)
def graphic_rank(n, graph):
    """Rank over F2 of the incidence columns, independently of any greedy forest order."""
    basis = {}
    for bit in bits(graph):
        i, j = divmod(bit.bit_length() - 1, n)
        word = (1 << i) | (1 << (n + j))
        while word:
            k = word.bit_length() - 1
            if k not in basis:
                basis[k] = word
                break
            word ^= basis[k]
    return len(basis)


def least_hall(rows, forbidden_row=None, forbidden_col=None):
    n = len(rows)
    allowed = [i for i in range(n) if i != forbidden_row]
    drop = (1 << forbidden_col) if forbidden_col is not None else 0
    for size in range(1, len(allowed) + 1):
        for group in combinations(allowed, size):
            neighbors = 0
            for i in group:
                neighbors |= rows[i]
            if (neighbors & ~drop).bit_count() < size:
                return size
    return n + 1


def failure_sizes(n, g, e, force):
    i, j = divmod(e, n)
    if force:
        return (least_hall(rows_of(n, g), i, j),
                least_hall(rows_of(n, transpose(n, g)), j, i))
    deleted = g & ~(1 << e)
    return least_hall(rows_of(n, deleted)), least_hall(rows_of(n, transpose(n, deleted)))


def two_shore_rails(c, n, bound, raw):
    """Both-shore Hall counters; one budget for each of forced and omitted rows."""
    def orientation(wires):
        force_cap = bound // 2
        omit_cap = (bound + 1) // 2
        take, omit = producer.small_hall_rails(c, n, omit_cap, wires)
        if force_cap != omit_cap:
            take, _ = producer.small_hall_rails(c, n, force_cap, wires)
        return take, omit

    def transposed(wires):
        return [wires[n * i + j] for j in range(n) for i in range(n)]

    take, omit = orientation(raw)
    dual_take, dual_omit = orientation(transposed(raw))
    return ([c.both(a, b) for a, b in zip(take, transposed(dual_take), strict=True)],
            [c.both(a, b) for a, b in zip(omit, transposed(dual_omit), strict=True)])


def sharp_examples(n, size):
    a = (size + 1) // 2
    b = size - a + 1
    singles = {(i, i) for i in range(size, n)}
    kept = {(i, j) for i in range(a) for j in range(a - 1)}
    kept.update((i, j) for i in range(a, size) for j in range(a - 1, size))
    omission = (0, a - 1)
    kept.add(omission)
    omitted_banks = pack_edges(n, kept | singles)
    assert failure_sizes(n, omitted_banks, n * omission[0] + omission[1], False) == (a, b)

    a = size // 2
    b = size - a
    kept = {(i, j) for i in range(a) for j in range(a)}
    kept.update((i, j) for i in range(a, size) for j in range(a, size))
    forcing = (0, a)
    kept.add(forcing)
    forced_banks = pack_edges(n, kept | singles)
    assert failure_sizes(n, forced_banks, n * forcing[0] + forcing[1], True) == (b, a)
    return [(omitted_banks, omission, True), (forced_banks, forcing, False)]


def small_shore_check():
    n = 3
    matrix_count = 1 << (n * n)
    actual = 0
    role_counts = Counter()
    for g in range(matrix_count):
        total, usage = matching_counts(n, g)
        if not total:
            continue
        rank = graphic_rank(n, g)
        # Measure the affected original component before deleting endpoints.
        rows = rows_of(n, g)
        for i, row in enumerate(rows):
            for bit in bits(row):
                j = bit.bit_length() - 1
                e = n * i + j
                todo, members = [i], {i}
                while todo:
                    v = todo.pop()
                    if v < n:
                        adjacent = {n + b.bit_length() - 1 for b in bits(rows[v])}
                    else:
                        adjacent = {a for a in range(n) if rows[a] & (1 << (v - n))}
                    todo.extend(adjacent - members)
                    members |= adjacent
                size = len(members) // 2
                for force, cap, should in ((True, size // 2, usage[e] > 0),
                                           (False, (size + 1) // 2, usage[e] < total)):
                    minima = failure_sizes(n, g, e, force)
                    assert (min(minima) > cap) == should
                    role_counts[force, graphic_rank(n, g ^ (1 << e)) < rank, should] += 1
                    actual += 1
    return actual, len(role_counts)


def big_cases():
    n = 12
    diag = {(i, i) for i in range(n)}
    base = diag | {(0, 1), (1, 0), (2, 3), (3, 2)}
    all_squares = [pack_edges(n, base)]
    options = [[(a, b) for a in v for b in v] for v in ((0, 1), (2, 3))]
    for opt in options:
        all_squares.extend(pack_edges(n, base - {e}) for e in opt)
    all_squares.extend(pack_edges(n, base - {e, f}) for e in options[0] for f in options[1])
    assert len(set(all_squares)) == 25
    graphs = list(all_squares)
    hard = sharp_examples(n, 6)
    for g, (i, j), compulsory in hard:
        described = n * i + j
        total, usage = matching_counts(n, g)
        assert total and usage[described] == (total if compulsory else 0)
        assert graphic_rank(n, g) == 17
        assert graphic_rank(n, g & ~(1 << described)) == 16
        graphs.append(g)
    # The first graph has an absent edge whose endpoint-deleted minor is feasible.
    # The second has a cycle edge on zero permitted permutations.
    graphs.extend(pack_edges(n, diag | extra) for extra in (
        {(0, 1)}, {(0, 1), (1, 2), (0, 2)}, set()))
    graphs.append((1 << (n * n)) - 1)
    rng = Random(801217)
    for _ in range(15):
        perm = rng.sample(range(n), n)
        graph = incidence(perm)
        for i in range(n * n):
            if rng.randrange(12) < 3:
                graph |= 1 << i
        graphs.append(graph)
    for g, _, _ in hard:
        for _ in range(5):
            r, c = rng.sample(range(n), n), rng.sample(range(n), n)
            graphs.append(pack_edges(n, ((r[i], c[j]) for bit in bits(g)
                                         for i, j in [divmod(bit.bit_length() - 1, n)])))
    assert len(graphs) <= 64 and len(graphs) == len(set(graphs))
    return graphs, all_squares


def replay(program, graphs, n):
    c = program.circuit
    count = len(graphs)
    universe = (1 << count) - 1
    inputs = [sum(((g >> i) & 1) << j for j, g in enumerate(graphs)) for i in range(n * n)]
    values = array('Q', inputs) if count <= 64 else list(inputs)
    inversions = []
    for i, (op, a, b) in enumerate(zip(c.ops, c.left, c.right, strict=True), len(inputs)):
        assert a < i and b < i
        if op == 8:
            word = values[a] & values[b]
        elif op == 14:
            word = values[a] | values[b]
        elif op == 2:
            inversions.append(i)
            word = universe ^ values[a]
        else:
            assert op in (0, 1)
            word = universe if op else 0
        values.append(word)
    assert inversions == c.inversions
    yes, no = program.reduced_positive, program.reduced_negative
    roles = Counter()
    selected = {}
    b = n + program.bound - 1
    for j, g in enumerate(graphs):
        rank = graphic_rank(n, g)
        public = max(g.bit_count() - rank, g.bit_count() - b)
        assert [i for i, w in enumerate(program.ranks) if values[w] >> j & 1] == [public]
        dense = rank > b
        assert bool(values[program.dense] >> j & 1) == dense
        assert bool(values[program.sparse] >> j & 1) != dense
        total, use = matching_counts(n, g)
        if not total:
            continue
        actual = sum(((values[w] >> j) & 1) << e for e, w in enumerate(program.incidence))
        assert actual & ~g == 0 and actual.bit_count() == n
        assert all(v.bit_count() == 1 for v in rows_of(n, actual) + rows_of(n, transpose(n, actual)))
        signature = sum(((values[w] >> j) & 1) << k for k, w in enumerate(reversed(inversions)))
        selected[g] = actual, public, signature
        for e in range(n * n):
            present = bool(g >> e & 1)
            cyclic = present and graphic_rank(n, g ^ (1 << e)) == rank
            reduced = present if dense else cyclic or bool(use[e])
            assert bool(values[yes[e]] >> j & 1) == reduced
            assert bool(values[no[e]] >> j & 1) != reduced
            role = ('missing' if not present else 'cycle' if cyclic else 'bridge',
                    'none' if not use[e] else 'all' if use[e] == total else 'some')
            roles['dense' if dense else 'tie' if rank == b else 'sparse', role] += 1
    return roles, selected


def trace_squares(selected, graphs):
    full, *rest = graphs
    recorded = set()
    for a, b in ((0, 2), (2, 0)):
        for i in (a, a + 1):
            chosen, m1, s1 = selected[full]
            edge = chosen & (((1 << 12) - 1) << (12 * i))
            middle = full ^ edge
            for j in (b, b + 1):
                second, m2, s2 = selected[middle]
                other = second & (((1 << 12) - 1) << (12 * j))
                last = middle ^ other
                third, m3, s3 = selected[last]
                assert last in rest and chosen != second != third
                assert (m1, m2, m3) == (2, 1, 0)
                assert s1 < s2 < s3
                recorded.add((s1, s2, s3))
    return sorted(recorded)


def check(n, bound, cases, variant=False):
    kw = {'hall_builder': two_shore_rails} if variant else {}
    program = producer.compile_matching(n, bound, **kw)
    gates = len(program.circuit.ops)
    inv = len(program.circuit.inversions)
    budget = max((n - 1)**2, n*n - (n + program.bound - 1)).bit_length()
    assert inv == budget
    roles, outputs = Counter(), {}
    batch = len(cases) if n == 12 else 256
    for i in range(0, len(cases), batch):
        counts, chosen = replay(program, cases[i:i + batch], n)
        roles.update(counts)
        outputs.update(chosen)
    return gates, inv, roles, outputs


def full_port_checks(n, outputs, cases):
    """Pair the two even path segments locally at every chosen port, including the mirror."""
    vertices, all_edges, block = doubled_host(n)
    clauses, fields, representatives = paired_panel_layout(vertices, all_edges)
    ports = representatives[:n*n], representatives[block:block+n*n], representatives[2*block:]
    length = 2*n - 1
    digests = []
    for graph, (i, j), compulsory in cases:
        actual = outputs[graph][0]
        assert bool(actual >> (n*i+j) & 1) == compulsory
        selected = set()
        for copy, word in enumerate((actual, incidence(tuple(range(n))))):
            positions = [None] * (2*n)
            for edge in bits(word):
                k = edge.bit_length() - 1
                row, col = divmod(k, n)
                positions[row], positions[n+col] = 2*col, 2*row
                selected.add(all_edges[copy*block+k])
            for group, position in enumerate(positions):
                start = copy * (vertices // 2) + group*length
                for lo, hi in ((0, position), (position+1, length)):
                    for a in range(lo, hi, 2):
                        selected.add((start+a, start+a+1))
        assert len(selected) * 2 == vertices
        assert {v for edge in selected for v in edge} == set(range(vertices))
        active = [e in selected for e in all_edges]
        named = bytes([0, *(0 if field is None else active[field] for field in fields)])
        assert sum(named[p] << k for k, p in enumerate(ports[0])) == actual
        matrix = [[(graph >> (n*a+b)) & 1 for b in range(n)] for a in range(n)]
        allowed = matrix_target(matrix, len(fields), ports)
        assert all(valid[value] for valid, value in zip(allowed, named[1:], strict=True))
        assert all(any(named[abs(literal)] ^ (literal < 0) for literal in row) for row in clauses)
        digests.append(sha256(named[1:]).hexdigest())
    return len(fields), len(clauses), digests


def undersized_rails():
    # Record the real local Boolean values on both Hall-negative controls.
    # Each conflict occurs on the sparse branch at rank exactly b=17.
    n = 12
    examples = sharp_examples(n, 6)
    c = producer.GateList(n * n)
    take, omit = two_shore_rails(c, n, 4, list(range(n * n)))
    inputs = [sum(((g >> e) & 1) << j for j, (g, _, _) in enumerate(examples))
              for e in range(n * n)]
    values = c.evaluate(inputs, (1 << len(examples)) - 1)
    conflicts = []
    for j, (g, (i, col), compulsory) in enumerate(examples):
        e = n * i + col
        assert graphic_rank(n, g ^ (1 << e)) == 16
        pair = tuple((values[w] >> j) & 1 for w in (take[e], omit[e]))
        assert pair == (1, 1)
        conflicts.append((e, compulsory, pair))
    return conflicts


def exceptional_sides(limit=100000, places=1024):
    def cost(n):
        q = ((n - 1) ** 2).bit_length()
        old = (n * n - n).bit_length()
        h = n * n - n + 2 - (1 << q)
        assert (old > q) == (h >= 2)
        return q, h

    successive = [(n, cost(n)[1]) for n in range(1, limit+1) if cost(n)[1] >= 2]
    projected, all_gaps = [], []
    for j in range(places):
        square = 1 << (2*j + 1)
        n = isqrt(square) + 1
        q, h = cost(n)
        assert q == 2*j + 1
        denominator = 1 << (j+1)
        assert (2*n-1)**2 - 2*denominator**2 == 4*h - 7
        zero_digit = isqrt(4*square) % 2 == 0
        assert zero_digit == (h >= 2)
        if h >= 2:
            all_gaps.append(n)
            if n <= limit:
                projected.append((n, h))
    assert successive == projected
    filtered = {n for x, exponent in ((5,3),(7,5),(9,6),(23,9))
                for n in [(x+1)//2] if cost(n) == (exponent-2,6)}
    assert filtered == {12}
    assert [(n,h) for n,h in successive if h <= 6] == [(2,2),(12,6)]
    return limit, len(successive), places, len(all_gaps)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--side-four', action='store_true')
    parser.add_argument('--two-shore', action='store_true')
    args = parser.parse_args()
    print('Integer side/bit bounds (searched sides, gaps, binary positions, gaps):', exceptional_sides())
    print('Forced and omitted minors on all feasible three-by-three inputs:', small_shore_check(), flush=True)
    print('Width-two actual Hall conflicts (edge, compulsory, two rails):', undersized_rails(), flush=True)
    limits = (2, 3, 4) if args.side_four else (2, 3)
    for n in limits:
        bounds = (2,) if n == 4 else range(1, n + 1)
        for h in bounds:
            gates, inv, roles, out = check(n, h, range(1 << (n*n)), args.two_shore)
            print('Exhaustive', (n,h), 'gates', gates, 'NOTs', inv,
                  'named words', len(out), 'rail pairs', sum(roles.values()), flush=True)
    graphs, squares = big_cases()
    gates, inv, roles, out = check(12, None, graphs, args.two_shore)
    assert inv == 7 and len(out) == len(graphs)
    assert all(roles['tie', ('bridge', t)] for t in ('none', 'all'))
    assert all(roles['sparse', ('cycle', t)] for t in ('none', 'all', 'some'))
    assert all(roles[x, ('missing', 'none')] for x in ('sparse','tie','dense'))
    print('Side 12 gates', gates, 'NOTs', inv, 'named words', len(out),
          'rail pairs', sum(roles.values()), 'square NOT signatures', trace_squares(out, squares),
          'branches', sorted(set(a for a, _ in roles)), flush=True)
    print('Tight bridge full named sites/clauses and byte hashes:',
          full_port_checks(12, out, sharp_examples(12, 6)), flush=True)


if __name__ == '__main__':
    main()
