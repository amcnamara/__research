"""Finite checks of clone discrepancy and truncated Boolean parity moments."""

from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product
from random import Random


def clone_control():
    # Four different copies of one triple protect the even-parity class.
    q = 4
    triples = [tuple(t[1:]) for t in permutations(range(q))]
    masks = range(1 << q)
    scale = len(triples) * q**3
    discrepancy = 0
    for a, b, c in product(masks, repeat=3):
        hits = sum((a >> x & 1) * (b >> y & 1) * (c >> z & 1) for x, y, z in triples)
        discrepancy = max(discrepancy, abs(hits*q**3 - len(triples)*a.bit_count()*b.bit_count()*c.bit_count()))

    corners = [bits for bits in product(range(2), repeat=3) if sum(bits) % 2]
    # Independent coordinate bijections represent four distinct tagged occurrences.
    placements = [[tuple((v + j*(k+1)) % q for k, v in enumerate(triple))
                   for triple in triples] for j in range(4)]
    count = passed = 0
    for masks3 in product(masks, repeat=3):
        base_raw = base_error = actual_loss = actual_error = 0
        base_two = base_even = lifted_two = lifted_even = 0
        for j, corner in enumerate(corners):
            for rows, is_base in ((product(range(q), repeat=3), True), (placements[j], False)):
                for row in rows:
                    bits = tuple(mask >> index & 1 for mask, index in zip(masks3, row))
                    truths = sum(a ^ b for a, b in zip(bits, corner))
                    if is_base:
                        base_two += truths == 2
                        base_even += truths % 2 == 0
                        base_raw += bits == corner
                        base_error += sum(bits) % 2
                    else:
                        lifted_two += truths == 2
                        lifted_even += truths % 2 == 0
                        actual_loss += bits == corner
                        actual_error += sum(bits) % 2
        assert abs(actual_loss*q**3 - base_raw*len(triples)) <= 4*discrepancy
        assert abs(actual_error*q**3 - base_error*len(triples)) <= 16*discrepancy
        # A public signed Not-2 block prints three clauses on each sample.
        two_diff = lifted_two*q**3 - base_two*len(triples)
        even_diff = lifted_even*q**3 - base_even*len(triples)
        assert abs(two_diff) <= 3*4*discrepancy
        assert abs(even_diff) <= 4*4*discrepancy
        # Multiply the corresponding discrepancy in v-e/4 by 12.
        assert abs(4*two_diff - 3*even_diff) <= 12*2*4*discrepancy
        if not actual_loss:
            assert actual_error*q**3 <= 32*discrepancy
            passed += 1
        count += 1
    return count, passed, Fraction(discrepancy, scale)


def cubic_cover():
    base_edges = list(combinations(range(4), 2))
    chords = [edge for edge in base_edges if 0 not in edge]
    labels = list(product(range(3), repeat=3))
    vertices = list(product(range(4), labels))
    vertex_index = {v: i for i, v in enumerate(vertices)}
    rows = [0] * len(vertices)
    graph = [[] for _ in vertices]
    edge = 0
    for a, b in base_edges:
        for z in labels:
            shifted = tuple((x + ((a, b) == chords[j])) % 3 for j, x in enumerate(z))
            u, v = vertex_index[a, z], vertex_index[b, shifted]
            graph[u].append(v)
            graph[v].append(u)
            rows[u] |= 1 << edge
            rows[v] |= 1 << edge
            edge += 1
    assert all(row.bit_count() == 3 for row in rows)
    girth = len(vertices) + 1
    for root in range(len(graph)):
        dist, parent = {root: 0}, {root: None}
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v in graph[u]:
                if v not in dist:
                    dist[v], parent[v] = dist[u] + 1, u
                    queue.append(v)
                elif parent[u] != v:
                    girth = min(girth, dist[u] + dist[v] + 1)
        assert len(dist) == len(graph)
    assert girth >= 9
    return rows, edge, 2*girth


def entry_oracle(rows, signs, target, degree):
    """Enumerate incident connected row sets, then tile their boundaries."""
    if not target:
        return 1
    budget = min(degree, target.bit_count()-2)
    if budget < 1:
        return 0
    frontier = [frozenset([i]) for i, row in enumerate(rows) if row & target]
    seen = set(frontier)
    pieces = {}
    while frontier:
        group = frontier.pop()
        boundary = support = 0
        sign = 1
        for i in group:
            support |= rows[i]
            boundary ^= rows[i]
            sign *= signs[i]
        if boundary and boundary & target == boundary:
            pieces[boundary] = (len(group), sign)
        if len(group) < budget:
            for j, row in enumerate(rows):
                extension = group | {j}
                if row & support and extension not in seen:
                    seen.add(extension)
                    frontier.append(extension)
    best = {0: (0, 1)}
    for part, (cost, phase) in pieces.items():
        for used, (prior_cost, prior_phase) in list(best.items()):
            if not used & part and prior_cost + cost <= budget:
                combined = used | part
                if combined not in best or best[combined][0] > prior_cost + cost:
                    best[combined] = prior_cost + cost, phase*prior_phase
    return best.get(target, (0, 0))[1]


def oracle_control():
    # Three disjoint two-row tree components include genuine multi-piece targets.
    groups = [(0,1,2), (2,3,4), (5,6,7), (7,8,9), (10,11,12), (12,13,14)]
    rows = [sum(1 << bit for bit in triple) for triple in groups]
    signs = [-1, -1, 1, -1, 1, 1]
    table = {}
    for selected in range(1 << len(rows)):
        target = 0
        phase = 1
        for i, row in enumerate(rows):
            if selected & (1 << i):
                target ^= row
                phase *= signs[i]
        if target.bit_count() <= 8:
            table[target] = phase
    rng = Random(853)
    tests = set(table)
    while len(tests) < 1000:
        target = rng.randrange(1 << 15)
        if target.bit_count() <= 8:
            tests.add(target)
    assert all(entry_oracle(rows, signs, s, 8) == table.get(s, 0) for s in tests)
    return len(tests)


def check_moments():
    rows, n, incidence_girth = cubic_cover()
    signs = [-1] + [1] * (len(rows)-1)
    xor = 0
    for r in rows:
        xor ^= r
    assert xor == 0 and signs.count(-1) == 1
    moments = {0: 1}
    for i, row in enumerate(rows):
        moments[row] = signs[i]
        for j in range(i):
            mask = row ^ rows[j]
            if mask.bit_count() <= 4:
                assert mask not in moments
                moments[mask] = signs[i] * signs[j]
    # With the checked girth, a nonempty sum of three or four rows
    # has at least five odd sites and cannot enter the degree-four table.
    sites = [1 << j for j in range(n)]
    words = {0, *sites, *(a | b for a, b in combinations(sites, 2))}
    unseen = words.copy()
    groups = 0
    while unseen:
        root = unseen.pop()
        group = {root ^ k: v for k, v in moments.items() if root ^ k in words}
        for u, phase in group.items():
            actual = {u ^ k: value for k, value in moments.items() if u ^ k in words}
            assert actual == {v: phase * sign for v, sign in group.items()}
        unseen.difference_update(group)
        groups += 1

    checked = 0
    for row, sign in zip(rows, signs):
        bits = [bit for bit in sites if bit & row]
        # A single set bit in the forbidden pattern gives odd parity;
        # two selected bits give even parity. Both corners exclude zero.
        bad = bits[0] if sign == 1 else bits[0] | bits[1]
        for term in [0, *sites]:
            assert moments.get(term ^ row, 0) == sign * moments.get(term, 0)
            loss = sum((-1)**((bad & part).bit_count()) * moments.get(term ^ part, 0)
                       for k in range(4) for subset in combinations(bits, k)
                       for part in [sum(subset)])
            assert loss == 0
            checked += 1
    return len(rows), n, incidence_girth, len(words), groups, checked


if __name__ == '__main__':
    print('Clone words, passing words, box discrepancy:', *clone_control())
    print('Entry-oracle comparisons:', oracle_control())
    print('Rows, sites, incidence girth, Gram indices, rank-one blocks, localized tests:',
          *check_moments())
