"""Exact extension counts and distant-match wiring for the switch cloud lift."""

from collections import Counter, deque
from itertools import product
from random import Random

from rigid_high_girth_native_switch_pins import cyclic_core


def passes(active, first, second, raw):
    if raw:
        return active + first + second != 2
    return not active or first == second


def block_ok(block, left, right, raw):
    i, j, k, t, g, h = block
    return passes(((left >> i) & 1) ^ t, ((right >> j) & 1) ^ g,
                  ((right >> k) & 1) ^ h, raw)


def core_counts():
    n, guards = cyclic_core()
    results = []
    for raw in (False, True):
        supported = Counter()
        for y in range(1 << n):
            bit = lambda j: (y >> j) & 1
            mask = 0
            for i, (positive, negatives) in enumerate(guards):
                a, b = positive
                choices = [left for left in (0, 1)
                           if passes(1 ^ left, bit(a), bit(b), raw)
                           and all(passes(left, bit(j), 1 ^ bit(k), raw) for j, k in negatives)]
                if not choices:
                    break
                # Only feasible complete words need a unique control. Keep
                # possible choices until the complete word has been checked.
                mask |= (1 << i) if len(choices) == 2 else 0
                if choices == [1]:
                    mask |= 1 << (i + len(guards))
            else:
                assert not mask
                supported[0] += 1
        assert supported == {0: 2}
        results.append(supported[0])
    return len(guards), tuple(results)


def ring_ok(word, q, raw):
    return all(passes(1, (word >> z) & 1, (word >> ((z + 1) % q)) & 1, raw)
               for z in range(q))


def private_pair_counts(q, raw):
    # Two private q-rings. The two ports of each clone use different
    # permutations into the rings; one pole asks for equality, one inequality.
    counts = Counter()
    for left, x, y in product(range(1 << q), repeat=3):
        if not (ring_ok(x, q, raw) and ring_ok(y, q, raw)):
            continue
        if all(passes(((left >> z) & 1) ^ 1,
                      (x >> z) & 1, (y >> ((z + 1) % q)) & 1, raw)
               and passes((left >> z) & 1, (x >> ((z + 1) % q)) & 1,
                          1 ^ ((y >> ((z + 2) % q)) & 1), raw) for z in range(q)):
            counts[left] += 1
    assert counts == {0: 2, (1 << q) - 1: 2}
    return counts


def evaluate_case(n_left, n_right, blocks, q, ports, core_mult):
    cloud = (1 << q) - 1
    lifted = [(q * i + z, q * j + (z + e) % q, q * k + (z + 2 * e + 1) % q, t, g, h)
              for e, (i, j, k, t, g, h) in enumerate(blocks) for z in range(q)]
    permanent = q * (n_right + 2 * n_left)
    n_core = (permanent + ports - 1) // ports
    counts = []
    for raw in (False, True):
        base = {a: sum(all(block_ok(e, a, y, raw) for e in blocks) for y in range(1 << n_right))
                for a in range(1 << n_left)}
        priv = private_pair_counts(q, raw)
        # Enumerate actual cloned right words and explicitly test their rings.
        rights = [y for y in range(1 << (q * n_right))
                  if all(ring_ok((y >> (j * q)) & cloud, q, raw) for j in range(n_right))]
        verified = 0
        for left in range(1 << (n_left * q)):
            group = [(left >> (q * i)) & cloud for i in range(n_left)]
            multiplier = core_mult[int(raw)] ** n_core
            for word in group:
                multiplier *= priv[word]
            actual = multiplier * sum(all(block_ok(e, left, y, raw) for e in lifted) for y in rights)
            if all(word in (0, cloud) for word in group):
                a = sum(int(word == cloud) << i for i, word in enumerate(group))
                expected = (1 << (n_left + n_core)) * base[a]
            else:
                expected = 0
            assert actual == expected
            verified += 1
        counts.append((verified, tuple(base.values())))
    return n_core, counts


class Graph:
    def __init__(self):
        self.adj = []

    def vertex(self):
        self.adj.append(set())
        return len(self.adj) - 1

    def pool(self, size):
        return [self.vertex() for _ in range(size)]

    def link(self, x, y):
        assert x != y and y not in self.adj[x]
        self.adj[x].add(y)
        self.adj[y].add(x)

    def unlink(self, x, y):
        self.adj[x].remove(y)
        self.adj[y].remove(x)

    def ball(self, start, radius):
        seen, frontier = {start}, {start}
        for _ in range(radius):
            frontier = {y for x in frontier for y in self.adj[x]} - seen
            if not frontier:
                break
            seen.update(frontier)
        return seen

    def girth_up_to(self, limit):
        best = limit + 1
        for start in range(len(self.adj)):
            dist, parent = {start: 0}, {start: -1}
            queue = deque([start])
            while queue:
                x = queue.popleft()
                if 2 * dist[x] >= best:
                    continue
                for y in self.adj[x]:
                    if y not in dist:
                        dist[y] = dist[x] + 1
                        parent[y] = x
                        queue.append(y)
                    elif y != parent[x] and parent[y] != x:
                        best = min(best, dist[x] + dist[y] + 1)
        return best


def distant_matching(graph, placeholders, anchors, target, rng=None):
    """Keep incidence girth strictly above target at every insertion."""
    left, free = list(placeholders), list(anchors)
    assert len(left) == len(free) and len(set(left + free)) == 2 * len(left)
    if rng is not None:
        rng.shuffle(left)
        rng.shuffle(free)
    matched = []
    switches = 0
    for l in left:
        near_l = graph.ball(l, target - 1)
        choice = next((i for i, r in enumerate(free) if r not in near_l), None)
        if choice is not None:
            r = free.pop(choice)
            graph.link(l, r)
            matched.append((l, r))
            continue
        r = free.pop()
        forbidden = near_l | graph.ball(r, target - 1)
        slot = next(i for i, (x, y) in enumerate(matched) if x not in forbidden and y not in forbidden)
        x, y = matched[slot]
        graph.unlink(x, y)
        graph.link(l, y)
        graph.link(x, r)
        matched[slot] = (x, r)
        matched.append((l, y))
        switches += 1
    assert {l for l, _ in matched} == set(placeholders)
    assert {r for _, r in matched} == set(anchors)
    return matched, switches


def check_repair():
    graph = Graph()
    x, l, y, r = graph.pool(4)
    # x--y and l--r have long and short pre-existing detours, respectively.
    # Greedy first inserts x--y; the last pair requires an exchange.
    chain = [x] + graph.pool(5) + [y]
    for a, b in zip(chain, chain[1:]):
        graph.link(a, b)
    graph.link(l, r)
    matching, switches = distant_matching(graph, [x, l], [y, r], 5)
    assert matching == [(x, r), (l, y)] and switches == 1
    assert graph.girth_up_to(12) == 9
    return switches


def check_wiring(q=192, target=12):
    graph = Graph()
    rng = Random(161803)
    names = ("left", "old0", "old1", "X", "Y")
    anchors = {name: graph.pool(q) for name in names}
    blocks = []
    classes = []
    rings = {}
    pin_slots = []
    for z in range(q):
        b = graph.vertex()
        blocks.append(b)
        for role in ("left", "old0", "old1"):
            graph.link(b, anchors[role][z])
    for role in ("old0", "old1", "X", "Y"):
        ring = graph.pool(q)
        classes.append((ring, anchors[role]))
        rings[role] = []
        for z in range(q):
            b, g = graph.pool(2)
            blocks.append(b)
            rings[role].append(b)
            graph.link(b, ring[z])
            graph.link(b, ring[(z + 1) % q])
            graph.link(b, g)
            pin_slots.append(g)
    for _ in (0, 1):
        slots = {role: graph.pool(q) for role in ("left", "X", "Y")}
        for role, pool in slots.items():
            classes.append((pool, anchors[role]))
        for ports in zip(*slots.values()):
            b = graph.vertex()
            blocks.append(b)
            for v in ports:
                graph.link(b, v)
    # Wiring-only core-port control. Make interacting pin anchors along one
    # long path. The genuine rigid core's two exact orientations are tested
    # independently above, not assumed of this path.
    pins = graph.pool(len(pin_slots))
    for first, second in zip(pins, pins[1:]):
        intermediate = graph.vertex()
        graph.link(first, intermediate)
        graph.link(intermediate, second)
    classes.append((pin_slots, pins))
    all_slots = [p for pool, _ in classes for p in pool]
    all_anchors = {p for _, pool in classes for p in pool}
    assert len(set(all_slots)) == len(all_slots) and not set(all_slots) & all_anchors
    owner, total_repairs = {}, 0
    for slots, sites in classes:
        matching, repairs = distant_matching(graph, slots, sites, target, rng)
        owner.update(matching)
        total_repairs += repairs
    pre = graph.girth_up_to(target + 4)
    assert pre > target
    # A slot is attached to a single final anchor; all contracted components
    # are stars, even where an anchor participates in several matching classes.
    quotient = Graph()
    index = {v: quotient.vertex() for v in range(len(graph.adj)) if v not in owner}
    for x, ys in enumerate(graph.adj):
        for y in ys:
            if x >= y or owner.get(x) == y or owner.get(y) == x:
                continue
            a, b = index[owner.get(x, x)], index[owner.get(y, y)]
            quotient.link(a, b)  # also checks loops and parallel edges
    post = quotient.girth_up_to(target)
    assert 3 * post > target and post > 4
    assert all(len(quotient.adj[index[b]]) == 3 for b in blocks)
    for role, cycle_blocks in rings.items():
        sites = {index[v] for v in anchors[role]}
        ring_graph = {v: set() for v in sites}
        for b in cycle_blocks:
            u, v = quotient.adj[index[b]] & sites
            ring_graph[u].add(v)
            ring_graph[v].add(u)
        assert all(len(vs) == 2 for vs in ring_graph.values())
        start = next(iter(sites))
        seen, stack = {start}, [start]
        while stack:
            for v in ring_graph[stack.pop()] - seen:
                seen.add(v)
                stack.append(v)
        assert seen == sites
    return len(owner), total_repairs, pre, post, q


if __name__ == "__main__":
    ports, core_mult = core_counts()
    # Contradictory active triangle gives exactly one supported old left bit.
    triangle = [(0, 0, 1, 0, 0, 0), (0, 1, 2, 0, 0, 0), (0, 2, 0, 0, 0, 1)]
    # Mixed guard/pole signs, unequal gated vs raw counts, and enough
    # permanent tests to use one full pin core and a second partial batch.
    mixed = [(0, 0, 1, 0, 1, 1), (1, 1, 2, 0, 1, 0), (2, 2, 0, 0, 0, 1),
             (0, 1, 2, 0, 1, 1), (1, 0, 2, 0, 1, 0), (2, 0, 1, 1, 0, 0)]
    one, counts1 = evaluate_case(1, 3, triangle, 3, ports, core_mult)
    two, counts2 = evaluate_case(3, 3, mixed, 3, ports, core_mult)
    assert (one, two) == (1, 2)
    assert counts1[0][1] == (8, 0) and counts1[1][1][0] < 8 and counts1[1][1][1] == 0
    assert counts2[0][1] != counts2[1][1]
    forced_repair = check_repair()
    matched, repairs, pre, post, q = check_wiring()
    rows = sum(n for n, _ in counts1 + counts2)
    print(f"{rows:,} cloned-left raw/gated extension counts; {ports}-port rigid core has "
          f"{core_mult} gated/raw orientations across all 8,192 right words")
    print(f"{matched:,} placeholder identifications, {repairs + forced_repair} two-edge repairs, "
          f"pre/post girths {pre}/{post}; four Hamilton rings on {q} sites each")
