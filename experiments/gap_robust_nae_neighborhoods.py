"""Exact controls for uniform opposed pairs on groups coupled by port equalities."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def printed_source(groups, links, seed):
    ports = 2 * groups
    prefix = 3 * groups
    sites = ports + prefix + len(links)
    rng = Random(seed)
    switch = [rng.randrange(2) for _ in range(sites)] if seed else [0] * sites
    rows = []
    for group in range(groups):
        for j in range(3):
            rows.append(((ports + 3 * group + j, 1), (2 * group, 0), (2 * group + 1, 0)))
    for edge, (u, v) in enumerate(links):
        helper = ports + prefix + edge
        for sign in (0, 1):
            rows.append(((u, 0), (v, 1), (helper, sign)))
    signed = [tuple((v, sign ^ switch[v]) for v, sign in row) for row in rows]
    return signed, sites, prefix


def row_distances(rows, start):
    incident = defaultdict(list)
    for index, row in enumerate(rows):
        for site, _ in row:
            incident[site].append(index)
    queue = deque([start])
    distance = {start: 0}
    while queue:
        current = queue.popleft()
        for site, _ in rows[current]:
            for other in incident[site]:
                if other not in distance:
                    distance[other] = distance[current] + 2
                    queue.append(other)
    return distance


def literal_truth_tables(rows, sites):
    # One bit per complete word, including every anchor and equality helper.
    words = 1 << sites
    universe = (1 << words) - 1
    columns = []
    for site in range(sites):
        span = 1 << site
        column = ((1 << span) - 1) << span
        stride = 2 * span
        while stride < words:
            column |= column << stride
            stride *= 2
        columns.append(column)
    pairs, passing = [], []
    for row in rows:
        values = [columns[v] ^ (universe if sign else 0) for v, sign in row]
        masks = [a ^ b for a, b in combinations(values, 2)]
        pairs.append(masks)
        passing.append(masks[0] | masks[1] | masks[2])
    losses = [universe]
    for good in passing:
        bad = universe ^ good
        losses = [(bucket & good) | (previous & bad)
                  for bucket, previous in zip(losses + [0], [0] + losses)]
    return universe, pairs, passing, losses


def port_minima(groups, links):
    minima = [len(links) + 1] * (1 << groups)
    for word in product(range(2), repeat=2 * groups):
        different = sum((word[2*i] ^ word[2*i+1]) << i for i in range(groups))
        loss = sum(word[u] ^ word[v] for u, v in links)
        required = different
        while True:
            minima[required] = min(minima[required], loss)
            if required == 0:
                break
            required = (required - 1) & different
    return minima


def literal_prefix_control(seed):
    groups = 3
    links = [(1, 2), (3, 4), (5, 0)]
    rows, sites, prefix = printed_source(groups, links, seed)
    universe, pairs, passing, losses = literal_truth_tables(rows, sites)
    minima = port_minima(groups, links)
    distances = [row_distances(rows, i) for i in range(prefix)]
    counts = []
    for radius in (0, 4, 100):
        future = []
        for i, dist in enumerate(distances):
            allowed = universe
            for j in range(i + 1, len(rows)):
                if dist[j] <= radius:
                    allowed &= passing[j]
            future.append(allowed)
        leaves = Counter()
        restricted = 0

        def visit(i, past, required):
            nonlocal restricted
            if i == prefix:
                actual = next(loss for loss, words in enumerate(losses) if words & past)
                assert actual == minima[required]
                leaves[required.bit_count()] += 1
                return
            eligible = [j for j, mask in enumerate(pairs[i]) if mask & past & future[i]]
            assert eligible
            if radius <= 4:
                assert len(eligible) == 3
            restricted += len(eligible) < 3
            for j in eligible:
                forced = (1 << (i // 3)) if j == 2 else 0
                visit(i + 1, past & pairs[i][j], required | forced)

        visit(0, universe, 0)
        if radius <= 4:
            expected = {h: comb(groups, h) * 19**h * 8**(groups-h)
                        for h in range(groups + 1)}
            assert leaves == expected
        else:
            assert restricted > 0 and leaves[3] == 0
        counts.append((radius, sum(leaves.values()), restricted))
    return counts


def reconstruct(rows, sites, prefix):
    graph = defaultdict(list)
    for i in range(prefix, len(rows), 2):
        (u, su), (v, sv), (helper, sh) = rows[i]
        assert rows[i+1] == ((u, su), (v, sv), (helper, sh ^ 1))
        parity = 1 ^ su ^ sv
        graph[u].append((v, parity))
        graph[v].append((u, parity))
    word = [None] * sites
    for root in graph:
        if word[root] is not None:
            continue
        word[root] = root % 2
        queue = [root]
        while queue:
            site = queue.pop()
            for other, parity in graph[site]:
                expected = word[site] ^ parity
                if word[other] is None:
                    word[other] = expected
                    queue.append(other)
                else:
                    assert word[other] == expected
    for (anchor, sa), (port, sp), _ in rows[:prefix]:
        if word[port] is None:
            word[port] = 0
        word[anchor] = 1 ^ sa ^ sp ^ word[port]
    word = [0 if value is None else value for value in word]
    assert all(len({word[v] ^ sign for v, sign in row}) > 1 for row in rows)


def balanced_cut_control():
    degree, ports = 648, 12
    rng = Random(1841)
    weights = Counter()
    for _ in range(degree):
        order = list(range(ports))
        rng.shuffle(order)
        weights.update(tuple(sorted(pair)) for pair in zip(order[::2], order[1::2]))
    cuts = [sum(weight for (u, v), weight in weights.items() if ((word >> u) ^ (word >> v)) & 1)
            for word in range(1 << ports) if ports // 3 <= word.bit_count() <= 2 * ports // 3]
    assert min(cuts) >= degree * ports // 6
    deviation = Fraction(2, 9) - Fraction(1, 6)
    assert degree * deviation**2 / 2 == 1
    assert Fraction(degree, 6) - 1 > (degree + Fraction(5, 2)) / 8
    return len(cuts), min(cuts)


def coarse_girth_control():
    # Two long cycles, a parallel edge, a loop, a triangle and an isolated group.
    groups = 12
    edges = [(0, 0), (0, 1), (0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 0),
             (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 5)]
    graph = [set() for _ in range(groups)]

    def distances(root):
        dist = {root: 0}
        queue = deque([root])
        while queue:
            site = queue.popleft()
            for other in graph[site]:
                if other not in dist:
                    dist[other] = dist[site] + 1
                    queue.append(other)
        return dist

    skipped = 0
    for u, v in edges:
        if distances(u).get(v, groups) <= 3:
            skipped += 1
        else:
            graph[u].add(v)
            graph[v].add(u)
    components = []
    covered = set()
    for root in range(groups):
        if root not in covered:
            components.append(root)
            covered.update(distances(root))
    for u, v in zip(components, components[1:]):
        graph[u].add(v)
        graph[v].add(u)
    assert len(distances(0)) == groups
    kept = [(u, v) for u in range(groups) for v in graph[u] if u < v]
    for u, v in kept:
        graph[u].remove(v)
        graph[v].remove(u)
        assert distances(u).get(v, groups) >= 4
        graph[u].add(v)
        graph[v].add(u)
    assert skipped == 3 and len(components) == 3
    return skipped, len(components) - 1


def rail_source(length, seed):
    columns = 3 * length
    rows, rail_links = [], []
    sites = 2 * columns

    def link(u, v):
        nonlocal sites
        helper = sites
        sites += 1
        for sign in (0, 1):
            rows.append(((u, 0), (v, 1), (helper, sign)))

    for side in (0, 1):
        for col in range(columns - 1):
            rail_links.append(len(rows))
            link(2 * col + side, 2 * (col + 1) + side)
    first = len(rows)
    for col in range(length):
        rows.append(((2 * col, 0), (2 * col + 1, 0), (sites, 1)))
        sites += 1
    for col in range(2 * length, columns):
        for _ in range(4):
            link(2 * col, 2 * col + 1)
    rng = Random(seed)
    switch = [rng.randrange(2) for _ in range(sites)] if seed else [0] * sites
    rows = [tuple((v, sign ^ switch[v]) for v, sign in row) for row in rows]
    assert len(rows) == 21 * length - 4 and sites == 17 * length - 2
    return rows, rail_links, first


def rail_controls(length, seed):
    rows, links, first = rail_source(length, seed)
    after = first + length
    offset = {0: 0, 1: 0}
    for index in links:
        (u, su), (v, sv), _ = rows[index]
        offset[v] = offset[u] ^ 1 ^ su ^ sv

    # Project the actual signed tests after rail contraction by enumerating
    # the shared private bit of each rung or the single anchor of each row.
    roots = list(product(range(2), repeat=2))

    def literals(row, root, private):
        (u, su), (v, sv), (_, sh) = row
        return (root[u % 2] ^ offset[u] ^ su, root[v % 2] ^ offset[v] ^ sv, private ^ sh)

    choices = []
    for row in rows[first:after]:
        masks = []
        for a, b in combinations(range(3), 2):
            mask = 0
            for k, root in enumerate(roots):
                if any(literals(row, root, h)[a] != literals(row, root, h)[b] for h in (0, 1)):
                    mask |= 1 << k
            masks.append(mask)
        choices.append(masks)

    def loss_on(indices, root):
        private_rows = defaultdict(list)
        for i in indices:
            private_rows[rows[i][2][0]].append(rows[i])
        return sum(min(sum(len(set(literals(row, root, h))) == 1 for row in bundle)
                       for h in (0, 1)) for bundle in private_rows.values())

    loss = [loss_on(range(first, len(rows)), root) for root in roots]
    assert sorted(loss) == [0, 0, 4 * length, 4 * length]
    full = sum(1 << k for k, value in enumerate(loss) if value == 0)
    distances = [row_distances(rows, i) for i in range(first, after)]
    for j, dist in enumerate(distances):
        assert min(dist[i] for i in range(after, len(rows))) == 4 * length + 2 - 2 * j
    for radius in range(4 * length + 4):
        distribution = {15: Fraction(1)}
        for j, masks in enumerate(choices):
            future = [i for i in range(first + j + 1, len(rows)) if distances[j][i] <= radius]
            local = sum(1 << k for k, root in enumerate(roots) if loss_on(future, root) == 0)
            next_dist = defaultdict(Fraction)
            for past, mass in distribution.items():
                eligible = [pair for pair in masks if past & pair & local]
                for pair in eligible:
                    next_dist[past & pair] += mass / len(eligible)
            distribution = next_dist
        invisible = sum(radius < 4 * length + 2 - 2*j for j in range(length))
        success = sum(mass for past, mass in distribution.items() if past & full)
        assert success == Fraction(2, 3)**invisible
        if radius <= 2 * length + 3:
            assert sum(distribution.values()) == 1
            assert all(past & full or min(loss[k] for k in range(4) if past & (1 << k)) == 4*length
                       for past in distribution)
    return 4 * length + 4


def link_projection():
    cases = 0
    for switch in product(range(2), repeat=3):
        for first, second in product(combinations(range(3), 2), repeat=2):
            admitted = set()
            for word in product(range(2), repeat=3):
                x, y, h = (v ^ s for v, s in zip(word, switch))
                literals = [(x, y ^ 1, h), (x, y ^ 1, h ^ 1)]
                if all(row[a] != row[b] for row, (a, b) in zip(literals, (first, second))):
                    admitted.add(word[:2])
            expected = {(bit, bit ^ switch[0] ^ switch[1]) for bit in (0, 1)}
            assert not admitted or admitted == expected
            cases += 1
    return cases


def fair_rail_probability(length):
    total = Fraction(0)
    for word in product(range(2), repeat=6*length):
        rail_loss = sum(a != b for a, b in zip(word, word[2:]))
        rung_loss = 4 * sum(word[2*i] != word[2*i+1] for i in range(2*length, 3*length))
        same = sum(word[2*i] == word[2*i+1] for i in range(length))
        for anchor_loss in range(same + 1):
            if 8 * (rail_loss + rung_loss + anchor_loss) < 21 * length - 4:
                total += Fraction(comb(same, anchor_loss), 1 << same)
    return total / (1 << (6 * length))


if __name__ == "__main__":
    radii = sum(rail_controls(length, seed) for length in range(1, 7) for seed in (0, 29))
    print(f"Rail radius and switch cases: {radii}; local link projections: {link_projection()}")
    print(f"Fair rail passing for L=1,2: {[str(fair_rail_probability(i)) for i in (1, 2)]}")
    for seed in (0, 37):
        print(f"Literal incidence balls, switch {seed}: {literal_prefix_control(seed)}")
    groups = 4
    links = [(u, v) for u, v in combinations(range(2*groups), 2) if u//2 != v//2]
    minima = port_minima(groups, links)
    native_rows = 3 * groups + 2 * len(links)
    for required, loss in enumerate(minima):
        if required.bit_count() >= 3:
            assert 8 * loss > native_rows
    for seed in range(32):
        reconstruct(*printed_source(groups, links, seed))
    print(f"Four-group complete coupling, minimum loss by forced set: {minima}")
    print(f"Balanced cuts checked and smallest crossing count: {balanced_cut_control()}")
    print(f"Short coarse cycles removed and bridges added: {coarse_girth_control()}")
