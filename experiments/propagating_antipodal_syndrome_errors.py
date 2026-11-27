"""Antipodal masks, ranks on reachable syndromes, and an explicit unmasked walk."""

from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import ceil, log2
from random import Random

from high_girth_near_parity_moments import cubic_cover


def sites(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def parity(mask):
    return mask.bit_count() % 2


def masked(row, offset, syndrome):
    pattern = (syndrome ^ offset) & row
    return pattern == 0 or pattern == row


def neighbors(rows):
    graph = [[] for _ in rows]
    for i, j in combinations(range(len(rows)), 2):
        common = rows[i] & rows[j]
        assert common.bit_count() <= 1
        if common:
            graph[i].append(j)
            graph[j].append(i)
    return graph


def pivot_table(masks):
    basis = {}
    for value in masks:
        while value:
            lead = value.bit_length() - 1
            if lead not in basis:
                basis[lead] = value
                break
            value ^= basis[lead]
    return basis


def image(choices, rows):
    value = 0
    for i, row in enumerate(rows):
        if choices >> i & 1:
            value ^= row
    return value


def functional(pair, rows):
    return sum(parity(pair & r) << i for i, r in enumerate(rows))


def breadth_paths(rows, graph, root, count):
    # Each entry is (target row, a geodesic from the root, unshifted pair).
    pending = deque([(root, (root,))])
    seen = {root}
    targets = []
    while pending and len(targets) < count:
        i, path = pending.popleft()
        if len(path) == 1:
            pair = sum(list(sites(rows[i]))[:2])
        else:
            assert not any(rows[k] & rows[i] for k in path[:-2])
            pair = rows[i] & ~rows[path[-2]]
        assert pair.bit_count() == 2
        targets.append((i, path, pair))
        for h in graph[i]:
            if h not in seen:
                seen.add(h)
                pending.append((h, path + (h,)))
    assert len(targets) == count
    return targets


def affine_probability(equations, fixed, assignment):
    basis = {}
    for mask, rhs in equations:
        rhs ^= parity(mask & assignment)
        reduced = mask & ~fixed
        while reduced:
            lead = reduced.bit_length() - 1
            if lead not in basis:
                basis[lead] = (reduced, rhs)
                break
            row, bit = basis[lead]
            reduced ^= row
            rhs ^= bit
        if not reduced and rhs:
            return Fraction(0)
    return Fraction(1, 1 << len(basis))


def unmasked_certificate(rows, offsets, order):
    m = len(rows)
    graph = neighbors(rows)
    counts = Counter(v for row in rows for v in sites(row))
    assert all(d % 2 == 0 for d in counts.values())
    k = ceil(log2(2*m))
    assert k <= m and len(pivot_table(rows)) == m-1
    prefixes, syndrome = {}, 0
    for e in order:
        prefixes[e] = syndrome
        syndrome ^= rows[e]
    assert syndrome == 0
    systems, targets = {}, {}
    for root in order:
        all_targets = breadth_paths(rows, graph, root, m)
        geodesic = next((path[:k] for _, path, _ in all_targets if len(path) >= k), None)
        if geodesic is not None:
            shared = rows[root] & rows[geodesic[1]]
            root_pair = shared | next(sites(rows[root] & ~shared))
            near = [(root, (root,), root_pair)]
            for j, h in enumerate(geodesic[1:], start=1):
                near.append((h, geodesic[:j+1], rows[h] & ~rows[geodesic[j-1]]))
        else:
            near, chosen = [], []
            for entry in all_targets:
                candidate = functional(entry[2], rows)
                if len(pivot_table(chosen+[candidate])) > len(chosen):
                    near.append(entry)
                    chosen.append(candidate)
                    if len(near) == k:
                        break
        assert len(near) == k and all(len(path) <= k for _, path, _ in near)
        targets[root] = near
        systems[root] = [(functional(pair, rows), parity(pair & (prefixes[root] ^ offsets[h])))
                         for h, _, pair in near]
        assert len(pivot_table(mask for mask, _ in systems[root])) == k
    fixed = assignment = 0
    prior = sum(affine_probability(eq, fixed, assignment) for eq in systems.values())
    assert prior <= Fraction(1, 2)
    for i in range(m):
        fixed |= 1 << i
        p0, p1 = [sum(affine_probability(eq, fixed, assignment | (b << i))
                      for eq in systems.values()) for b in (0, 1)]
        assert p0 + p1 == 2 * prior
        if p1 < p0:
            assignment |= 1 << i
        prior = min(p0, p1)
    assert prior == 0
    start = image(assignment, rows)

    def repair(s, path):
        e = path[0]
        if not masked(rows[e], offsets[e], s):
            return [e]
        assert len(path) >= 2
        h = path[1]
        assert not masked(rows[e], offsets[e], s ^ rows[h])
        first = repair(s, path[1:])
        last = repair(s ^ rows[e], path[1:])
        return first + [e] + list(reversed(last))

    clean = []
    detoured = 0
    for root in order:
        original = start ^ prefixes[root]
        h, path, pair = next((h, path, pair) for h, path, pair in targets[root]
                             if parity(pair & (original ^ offsets[h])))
        segment = repair(original, path)
        assert len(segment) <= (1 << len(path)) - 1
        detoured += len(segment) > 1
        clean.extend(segment)

    # Verify from scratch, without using the ranks or detour recursion.
    s, target = start, 0
    for e in clean:
        assert not masked(rows[e], offsets[e], s)
        target ^= 1 ^ parity(offsets[e])
        s ^= rows[e]
    assert target == 1 and s == start and len(clean) < 4*m*m
    return k, detoured, len(clean)


def rank_controls(rows):
    graph = neighbors(rows)
    degrees = Counter(v for row in rows for v in sites(row))
    assert all(d % 2 == 0 for d in degrees.values())
    d = max(degrees.values())
    circuit = len(pivot_table(rows)) == len(rows)-1
    ranks = []
    for root in range(len(rows)):
        targets = breadth_paths(rows, graph, root, len(rows))
        masks = [functional(pair, rows) for _, _, pair in targets]
        rank = len(pivot_table(masks))
        assert all(masks) and len(rows) <= 3*(d-1)*rank
        assert d <= 4*rank + 1 and len(rows) <= 12*rank**2
        if circuit:
            assert 6*(rank+1) >= len(rows)
        ranks.append(rank)
    return min(ranks), max(ranks)


def two_center_dependency(d):
    u = lambda i: 1 << (2+i)
    v = lambda i: 1 << (2+d+i%d)
    return [1 | u(i) | v(i) for i in range(d)] + [2 | u(i) | v(i+1) for i in range(d)]


def local_tree_controls(rows, depth):
    graph = neighbors(rows)
    for root in range(len(rows)):
        chosen = set()
        pending = [(root, 0, 0)]
        frontier = []
        while pending:
            i, prior, level = pending.pop()
            assert i not in chosen
            chosen.add(i)
            pairs = list(sites(rows[i] & ~prior))[:2]
            assert len(pairs) == 2
            if level == depth:
                frontier.append((i, pairs))
                continue
            for bit in pairs:
                h = next(j for j in graph[i] if rows[j] & bit)
                pending.append((h, bit, level + 1))
        p = [sum(pair) for _, pair in frontier]
        assert len(p) == 1 << depth and len(pivot_table(functional(pair, rows) for pair in p)) == len(p)
        for i, (row, pair) in enumerate(frontier):
            ext = next(j for j in graph[row] if rows[j] & pair[0])
            assert [parity(q & rows[ext]) for q in p] == [int(i == j) for j in range(len(p))]
    return len(rows)


def cubic_rows(graph):
    rows = [0] * len(graph)
    edges = {(i, j) if i < j else (j,i) for i, adjacent in enumerate(graph) for j in adjacent}
    for e, (i, j) in enumerate(sorted(edges)):
        rows[i] |= 1 << e
        rows[j] |= 1 << e
    return rows


def satisfiable_foil(rows, matching):
    assert all((r & matching).bit_count() == 1 for r in rows)
    graph = neighbors(rows)
    first, second = 0, graph[0][0]
    order = [first, second] + [j for j in range(len(rows)) if j not in (first, second)]
    syndrome = sum_preferred = 0
    offsets = [0] * len(rows)
    for e in order:
        if e != second:
            offsets[e] = next(bit for bit in sites(rows[e]) if not masked(rows[e], bit, syndrome))
        assert offsets[e].bit_count() in (0, 1)
        assert not masked(rows[e], offsets[e], syndrome)
        target = 1 ^ parity(offsets[e])
        sum_preferred += target
        syndrome ^= rows[e]
    assert syndrome == 0 and sum_preferred == 1
    return offsets


def small_phase_controls(rows):
    span = sorted({image(i, rows) for i in range(1 << len(rows))})
    assert len(span) == 8
    offsets = satisfiable_foil(rows, 1 | (1 << 5))
    targets = [1 ^ parity(e) for e in offsets]
    index = {s: i for i, s in enumerate(span)}
    for f in range(1 << len(span)):
        found = False
        for e, row in enumerate(rows):
            for i, s in enumerate(span):
                err = ((f >> i) ^ (f >> index[s ^ row]) ^ targets[e]) & 1
                found |= bool(err and not masked(row, offsets[e], s))
        assert found

    # A nonconstant eligible phase when the preferred parities are consistent.
    # Its derivatives are supported at the center and its translate by the row.
    s0 = span[3]
    offsets = [s0 & b if parity(s0 & b) else (s0 & b) ^ b for b in rows]
    assert all(parity(t) for t in offsets)
    graph = neighbors(rows)
    for root, row in enumerate(rows):
        paths = breadth_paths(rows, graph, root, len(rows))
        for s in span:
            err = (s == s0) ^ ((s ^ row) == s0)
            if err:
                assert masked(row, offsets[root], s)
                assert all(not parity(pair & (s ^ offsets[h])) for h, _, pair in paths)
    return 1 << len(span)


def fourier_leakage_control():
    # The lines {a,b,a+b} on 15 nonzero four-bit sites form a linear
    # ternary system. It is a control for the core identity, without port types.
    triples = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,16), 2)})
    rows = [sum(1 << (x-1) for x in triple) for triple in triples]
    target = 31109984404
    offsets = [0 if target >> e & 1 else (r & -r) for e, r in enumerate(rows)]
    basis = list(pivot_table(rows).values())
    span = [image(x, basis) for x in range(1 << len(basis))]
    index = {s: i for i, s in enumerate(span)}
    directions = [index[r] for r in rows]
    costs = [sum(parity(y & d) != (target >> e & 1) for e, d in enumerate(directions))
             for y in range(len(span))]
    assert min(costs) == 9 and 4 * min(costs) > len(rows)
    for e, row in enumerate(rows):
        assert 4 * sum(masked(row, offsets[e], s) for s in span) == len(span)
    for phase in ([0] * len(span), [int(i == 7) for i in range(len(span))],
                  [int((i & 73) == 73) ^ int((i & 38) == 38) for i in range(len(span))]):
        walsh = [1-2*x for x in phase]
        step = 1
        while step < len(walsh):
            for base in range(0, len(walsh), 2*step):
                for i in range(base, base+step):
                    x, y = walsh[i], walsh[i+step]
                    walsh[i], walsh[i+step] = x+y, x-y
            step *= 2
        failures = outside = 0
        for i, s in enumerate(span):
            for e, row in enumerate(rows):
                err = phase[i] ^ phase[i ^ directions[e]] ^ (target >> e & 1)
                failures += err
                outside += err and not masked(row, offsets[e], s)
        assert failures * len(span) == sum(v*v*c for v,c in zip(walsh,costs))
        assert 4 * outside >= (4 * min(costs) - len(rows)) * len(span)
    return len(rows), len(span), min(costs)


if __name__ == "__main__":
    tetrahedron = cubic_rows([[j for j in range(4) if i != j] for i in range(4)])
    print("syndrome phases excluded on the satisfying four-row foil:", small_phase_controls(tetrahedron))
    large, n, girth = cubic_cover()
    assert n == 162 and girth == 18
    matching = sum(1 << j for j in (*range(27), *range(135, 162)))
    satisfiable_foil(large, matching)
    print("108-row core, geodesic rank range and depth-two roots:", rank_controls(large),
          local_tree_controls(large, 2))
    print("two-center core rank ranges:", [rank_controls(two_center_dependency(d)) for d in (4, 8, 16, 32)])
    rng = Random(7131)
    offsets = [sum(bit for bit in sites(row) if rng.randrange(2)) for row in large]
    if sum(1 ^ parity(t) for t in offsets) % 2 == 0:
        offsets[0] ^= large[0] & -large[0]
    order = list(range(len(large)))
    rng.shuffle(order)
    print("odd certificate: nearby rows, repaired original steps, total unmasked length:",
          unmasked_certificate(large, offsets, order))
    high = two_center_dependency(32)
    high_offsets = [sum(bit for bit in sites(row) if rng.randrange(2)) for row in high]
    if sum(1 ^ parity(t) for t in high_offsets) % 2 == 0:
        high_offsets[0] ^= high[0] & -high[0]
    print("high-degree, short-diameter odd certificate:", unmasked_certificate(high, high_offsets, list(range(len(high)))))
    print("Fourier leakage control: rows, syndromes, preferred minimum:", fourier_leakage_control())
