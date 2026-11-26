"""Check bridge-tree affine messages for saturated spin guards on mixed-rank joins."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from quadratic_pair_dichotomy import bits, image, parity, rank
from saturated_port_cuts import affine_fiber, count, legal


def xor_all(values):
    out = 0
    for value in values:
        out ^= value
    return out


def subwords(mask):
    generators = [1 << j for j in bits(mask)]
    return (image(generators, n) for n in range(1 << len(generators)))


def decomposition(groups, rows):
    # Delete each edge in turn to test the bridge definition independently.
    edges = [(a, b) for a, b in combinations(range(len(groups)), 2)
             if any(rows[j] & groups[b] for j in bits(groups[a]))]

    def reachable(start, kept):
        seen, stack = {start}, [start]
        while stack:
            v = stack.pop()
            for a, b in kept:
                u = b if v == a else a if v == b else None
                if u is not None and u not in seen:
                    seen.add(u)
                    stack.append(u)
        return seen

    blocks = set(range(len(groups)))
    bridges = {e for e in edges if e[1] not in reachable(e[0], [f for f in edges if f != e])}
    bags = []
    while blocks:
        bag = reachable(min(blocks), [e for e in edges if e not in bridges])
        bags.append(sorted(bag))
        blocks -= bag
    owner = {i: j for j, bag in enumerate(bags) for i in bag}
    tree = {i: set() for i in range(len(bags))}
    for x, y in bridges:
        tree[owner[x]].add(owner[y])
        tree[owner[y]].add(owner[x])
    return bags, tree, bridges


def section_patterns(children, k):
    """Separate different active child IDs, then choose independent nonzero labels."""
    yield (), ()
    if not children or not k:
        return
    width = (len(children)-1).bit_length()
    seen = set()
    for count_bits in range(min(width, k-1)+1):
        for digits in combinations(range(width), count_bits):
            colors = {}
            for i, child in enumerate(children):
                code = sum((i >> j & 1) << t for t, j in enumerate(digits))
                by_label = colors.setdefault(code, {})
                for label, points in child.items():
                    if label:
                        by_label.setdefault(label, []).extend((i, p, w) for p, w in points.items())
            for size in range(1, min(k, len(colors))+1):
                for selected in combinations(colors, size):
                    columns = [colors[c] for c in selected]
                    for labels in product(*columns):
                        if rank(labels) != size:
                            continue
                        options = tuple(tuple(col[d]) for col, d in zip(columns, labels))
                        key = tuple(sorted(options))
                        if key not in seen:
                            # The label of a child witness is intrinsic to the word.
                            seen.add(key)
                            yield labels, options


class BagQueries:
    def __init__(self, rows, groups, labels, k, children, metrics):
        self.k = k
        self.rows = rows
        self.mask = sum(groups)
        self.coords = list(bits(self.mask))
        self.metrics = metrics
        self.patterns = list(section_patterns(children, k))
        self.local_rows = [self.pack(rows[j]) for j in self.coords]
        self.local_groups = [self.pack(g) for g in groups]
        self.columns = [labels[j] for j in self.coords]
        self.actual = [(x, image(labels, x)) for x in subwords(self.mask)
                       if legal(rows, groups, x)]

    def pack(self, global_mask):
        return sum((global_mask >> j & 1) << i for i, j in enumerate(self.coords))

    @lru_cache(None)
    def linear_count(self, label, equalities):
        target = label | sum(b << (self.k+i) for i, (_, b) in enumerate(equalities))
        cols = [col | sum((mask >> j & 1) << (self.k+i)
                          for i, (mask, _) in enumerate(equalities))
                for j, col in zip(self.coords, self.columns)]
        return count(self.local_rows, self.local_groups, cols, target)

    def allowed_count(self, label, pins, flats):
        # Each forbidden flat requires every candidate functional to take value 1.
        total = 0
        for subset in range(1 << len(flats)):
            eqs = set(pins)
            for i in bits(subset):
                eqs.update((p, 1) for p in flats[i])
            total += (-1 if parity(subset) else 1)*self.linear_count(label, tuple(sorted(eqs)))
        direct = sum(d == label and all(parity(x & p) == bit for p, bit in pins)
                     and all(any(not parity(x & p) for p in flat) for flat in flats)
                     for x, d in self.actual)
        assert direct == total
        self.metrics['flat_counts'] += 1
        return total

    def find(self, target, pins=()):
        for labels, options in self.patterns:
            local = target ^ xor_all(labels)
            flats = [set(p for _, p, _ in group) for group in options]
            if not self.allowed_count(local, pins, flats):
                continue
            fixed, x = list(pins), 0
            for j in self.coords:
                unit = 1 << j
                if self.allowed_count(local, fixed + [(unit, 0)], flats):
                    fixed.append((unit, 0))
                else:
                    fixed.append((unit, 1))
                    x |= unit
            parent = x
            used = set()
            for group in options:
                child, _, extension = next((i, p, w) for i, p, w in group if not parity(parent & p))
                assert child not in used
                used.add(child)
                x |= extension
            self.metrics['max_active'] = max(self.metrics['max_active'], len(used))
            return x
        return None


def solve_graph(rows, groups, labels, k, metrics):
    bags, tree, bridges = decomposition(groups, rows)
    assert not bags or len(bridges) == len(bags)-1  # test instances are connected
    masks = [sum(groups[i] for i in sites) for sites in bags]

    def visit(bag, parent):
        submask = masks[bag]
        children = []
        for j in sorted(tree[bag] - {parent}):
            below, child = visit(j, bag)
            submask |= below
            children.append(child)
        parent_mask = masks[parent] if parent is not None else 0
        query = BagQueries(rows, [groups[i] for i in bags[bag]], labels, k, children, metrics)
        messages = {}
        for target in range(1 << k):
            first = query.find(target)
            if first is None:
                continue
            origin = image(rows, first & masks[bag]) & parent_mask
            points = {origin: first}
            while True:
                differences = [p ^ origin for p in points if p != origin]
                coordinates = list(bits(parent_mask))
                columns = [sum((v >> j & 1) << i for i, v in enumerate(differences))
                           for j in coordinates]
                _, annihilator = affine_fiber(columns, 0)
                for dual in annihilator:
                    test = image([1 << j for j in coordinates], dual)
                    local_test = image(rows, test) & masks[bag]
                    word = query.find(target, [(local_test, parity(origin & test) ^ 1)])
                    if word is not None:
                        out = image(rows, word & masks[bag]) & parent_mask
                        assert parity((origin ^ out) & test) and out not in points
                        points[out] = word
                        break
                else:
                    break
            messages[target] = points
        # Entire subtree oracle with no parent present. All actual boundary
        # covectors and all possible parent spins are independently verifiable.
        attainable = {}
        subgroups = [g for g in groups if g & submask]
        for w in subwords(submask):
            if legal(rows, subgroups, w):
                out = image(rows, w & masks[bag]) & parent_mask
                attainable.setdefault(image(labels, w), set()).add(out)
        assert set(attainable) == set(messages)
        for d, full in attainable.items():
            reps = messages[d]
            base = next(iter(reps))
            assert set(reps) <= full
            assert rank([p ^ base for p in full]) == len(reps)-1
            assert rank([p ^ base for p in reps]) == len(reps)-1
            for cov, word in reps.items():
                assert word & ~submask == 0 and legal(rows, subgroups, word)
                assert image(labels, word) == d and (image(rows, word) & parent_mask) == cov
            for spin in subwords(parent_mask):
                assert any(not parity(spin & p) for p in reps) == any(not parity(spin & p) for p in full)
                metrics['port_tests'] += 1
            metrics['discarded'] += len(full)-len(reps)
        metrics['bags'] += 1
        metrics['targets'] += 1 << k
        return submask, messages

    _, result = visit(0, None)
    # Verify the vanishing of each bridge on each feasible full assignment.
    for w in range(1 << len(rows)):
        if legal(rows, groups, w):
            for a, b in bridges:
                assert not parity((w & groups[a]) & image(rows, w & groups[b]))
            metrics['bridge_scalars'] += len(bridges)
    return result


def instance(dimensions, edges, rng, specified_ranks=None):
    groups, n = [], 0
    for width in dimensions:
        groups.append(((1 << width)-1) << n)
        n += width
    rows = [0]*n
    ranks = set()
    for index, (a, b) in enumerate(edges):
        wanted = (specified_ranks[index] if specified_ranks else
                  rng.randint(1, min(dimensions[a], dimensions[b])))
        while True:
            matrix = [rng.randrange(1 << dimensions[b]) for _ in range(dimensions[a])]
            if rank(matrix) == wanted:
                break
        ranks.add(wanted)
        for row, j in zip(matrix, bits(groups[a])):
            for pos, k in enumerate(bits(groups[b])):
                if row >> pos & 1:
                    rows[j] |= 1 << k
                    rows[k] |= 1 << j
    return rows, groups, ranks


def check():
    rng = Random(378112)
    metrics = Counter()
    ranks = set()
    shapes = [([2, 2, 2, 1, 1, 1], [(0,1),(1,2),(2,0),(1,3),(3,4),(3,5)]),
              ([1, 1, 1, 2, 2, 1, 1], [(0,1),(1,2),(2,0),(2,3),(3,4),(4,5),(5,3),(5,6)]),
              ([2, 2, 1, 2, 1], [(0,1),(0,2),(0,3),(0,4)]),
              ([1, 2, 2, 1, 2], [(0,1),(1,2),(2,3),(3,4)]),
              ([3, 3, 1], [(0,1),(1,2)])]
    for _ in range(4):
        for dims, edges in shapes:
            rows, groups, seen = instance(dims, edges, rng)
            ranks |= seen
            k = rng.randrange(1,4)
            labels = [rng.randrange(1 << k) for _ in rows]
            solve_graph(rows, groups, labels, k, metrics)
            metrics['graphs'] += 1
    # A witness at target 111 requires three independently labeled leaves.
    rows, groups, seen = instance([1]*5, [(0,i) for i in range(1,5)], rng)
    assert len(solve_graph(rows, groups, [0,1,2,4,1], 3, metrics)) == 8
    metrics['graphs'] += 1
    # An edge between two forced scalar ones rejects target 11.
    rows, groups, seen = instance([1, 1], [(0,1)], rng)
    assert 3 not in solve_graph(rows, groups, [1,2], 2, metrics)
    metrics['graphs'] += 1
    # A rank-three bridge with forceful labels, and a zero-rank readout.
    rows, groups, seen = instance([3, 3], [(0,1)], rng, [3])
    ranks |= seen
    solve_graph(rows, groups, [0]*6, 0, metrics)
    metrics['graphs'] += 1
    assert metrics['max_active'] == 3 and metrics['discarded'] and ranks == {1,2,3}
    print('ranks', sorted(ranks), dict(sorted(metrics.items())))


if __name__ == '__main__':
    check()
