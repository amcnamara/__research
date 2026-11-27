"""Check the one-third matching hull criterion and the guarded coloring compiler."""

from collections import Counter, defaultdict
from itertools import combinations, product


def bit_basis(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return basis


def flexible(rows):
    """Check whether each site changes on the all-odd binary fiber."""
    masks = [sum(1 << i for i in row) for row in rows]
    basis = bit_basis(masks)
    for i in set().union(*map(set, rows)):
        unit = 1 << i
        while unit and unit.bit_length() - 1 in basis:
            unit ^= basis[unit.bit_length() - 1]
        if not unit:
            return False
    return True


def read_two_controls():
    size = 5
    universe = list(combinations(range(size), 3))
    count = passed = rejected = intersection = 0
    for nr in range(1, 6):
        for rows in combinations(universe, nr):
            degrees = Counter(i for row in rows for i in row)
            if max(degrees.values()) > 2:
                continue
            masks = [sum(1 << i for i in row) for row in rows]
            exact = {w for w in range(1 << size)
                     if all((w & m).bit_count() == 1 for m in masks)}
            # On these small systems the affirmative cases admit three
            # explicit words with coordinate average 1/3.
            union = (1 << size) - 1
            certificate = any(not (u & v) and (union ^ (u | v)) in exact
                              for u in exact for v in exact)
            obstructed = False
            for k in range(1, nr + 1, 2):
                for subset in combinations(rows, k):
                    contacts = Counter(i for row in subset for i in row)
                    if sum(v == 1 for v in contacts.values()) == 1:
                        site = next(i for i, d in contacts.items() if d == 1)
                        assert all(w & (1 << site) for w in exact)
                        obstructed = True
            assert certificate == (not obstructed)
            count += 1
            passed += certificate
            rejected += obstructed
            intersection += flexible(rows)
    # An odd shore with a bridge occurs at three rows on four sites.
    assert rejected and passed and intersection
    return count, passed, rejected, intersection


class Router:
    def __init__(self):
        self.n = 0
        self.rows = []
        self.swaps = 0

    def new(self):
        t = self.n
        self.n += 1
        return t

    def equal(self, x, y):
        p, q = self.new(), self.new()
        self.rows.extend([(x, p, q), (y, p, q)])

    def disk(self, x, y, z):
        p, q, r = self.new(), self.new(), self.new()
        self.rows.extend([(x, p, q), (y, q, r), (z, r, p)])

    def cross(self, a, b):
        c, d, e = self.new(), self.new(), self.new()
        self.disk(a, b, c)
        self.disk(b, c, d)
        self.disk(a, c, e)
        self.swaps += 1
        return e, d

    def split(self):
        uses = defaultdict(list)
        rows = [list(row) for row in self.rows]
        for i, row in enumerate(rows):
            for j, site in enumerate(row):
                uses[site].append((i, j))
        self.rows = rows
        for locs in uses.values():
            if len(locs) <= 3:
                continue
            copies = [self.new() for _ in locs]
            for copy, (i, j) in zip(copies, locs):
                self.rows[i][j] = copy
            for a, b in zip(copies, copies[1:]):
                self.equal(a, b)


def routed_core(n, edges):
    # Vertex tests followed by the edge pair tests. Slack never needs a wire.
    terminals = [[(v, c) for c in range(3)] for v in range(n)]
    terminals.extend([[(u, c), (v, c)] for u, v in edges for c in range(3)])
    requested = [key for row in terminals for key in row]
    builder = Router()
    train = []
    order = sorted(range(len(requested)), key=requested.__getitem__)
    last = {}
    for term in order:
        key = requested[term]
        site = builder.new()
        if key in last:
            builder.equal(last[key], site)
        last[key] = site
        train.append((term, site))
    for target in range(len(train)):
        j = next(i for i in range(target, len(train)) if train[i][0] == target)
        while j > target:
            a, x = train[j - 1]
            b, y = train[j]
            assert requested[a] != requested[b]
            y2, x2 = builder.cross(x, y)
            train[j-1:j+1] = [(b, y2), (a, x2)]
            j -= 1
    pos = 0
    for row in terminals:
        sites = [train[i][1] for i in range(pos, pos + len(row))]
        if len(sites) == 2:
            sites.append(builder.new())
        builder.rows.append(tuple(sites))
        pos += len(row)
    builder.split()
    degrees = Counter(i for row in builder.rows for i in row)
    assert max(degrees.values()) <= 3
    assert all(len(set(r)) == 3 for r in builder.rows)
    assert flexible(builder.rows)
    return builder.swaps, len(degrees), len(builder.rows)


def graph_colorings(n, edges):
    return sum(all(colors[u] != colors[v] for u, v in edges)
               for colors in product(range(3), repeat=n))


def hub_controls(degree=8):
    # At a palette hub of color 0, alternate the other endpoint between
    # colors 1 and 2. Enumerate every row selection obeying read-two at
    # the hub, including supersets of some globally consistent selections.
    choices = [set(items) for k in range(3)
               for items in combinations(range(degree), k)]
    seen = 0
    worst = 1 << (3*degree)
    for by_color in product(choices, repeat=3):
        ups, downs = [], []
        for i in range(degree):
            missing = 3 - (1 + i % 2)
            for c in range(3):
                if i not in by_color[c]:
                    (downs if c == missing else ups).append(3*i+c)
        pair_count = min(len(ups), len(downs))
        assert pair_count >= degree-4
        worst = min(worst, pair_count)
        seen += 1
    # Explicitly construct distinct equal-load syndrome patterns on the
    # two stars attaining the smallest possible number of negative flips.
    bad = 0
    for off in (0, 1):
        ups = list(range(0, 3*degree, 3))
        downs = [3*i + 2 - i % 2 for i in range(degree)]
        downs = downs[(4*off):(4*off+degree-4)]
        syndromes = set()
        for switches in product(range(2), repeat=len(downs)):
            bits = [(u, d) for u, d, b in zip(ups, downs, switches) if b]
            plus = {u for u, _ in bits}
            minus = {d for _, d in bits}
            assert len(plus) == len(minus) and not plus & minus
            syndromes.add(frozenset(plus | minus))
        assert len(syndromes) == 2**len(downs)
        bad += len(syndromes) - 1
    return seen, worst, bad


def guard_check():
    witnesses = 0
    for g, x, y in product(range(2), repeat=3):
        actual = []
        for p, q, h, z, barx in product(range(2), repeat=5):
            if x+barx == 1 and p+q+barx == q+g+h == p+y+z == 1:
                actual.append((p, q, h, z))
        assert bool(actual) == (not g or x+y <= 1)
        if g and actual:
            assert actual == [(x, 0, 0, 1-x-y)]
        witnesses += len(actual)
    return witnesses


def guarded_boolean_control():
    # One guarded clause, two 3-ORs, four triangle NAE tests.
    # Verify projections on all raw inputs; each valid triangle can
    # be colored by a permutation of its three colors.
    permutations = [a for a in product(range(3), repeat=3) if len(set(a)) == 3]
    for inputs in product(range(2), repeat=3):
        has_lift = any(all(a != b for a, b in zip(inputs, perm))
                       for perm in permutations)
        assert has_lift == (len(set(inputs)) > 1)
    for g, *inputs in product(range(2), repeat=4):
        extended = 0
        for y, u, v in product(range(2), repeat=3):
            triples = [(1-g, inputs[0], u), (1-u, y, 0),
                       (1-y, inputs[1], v), (1-v, inputs[2], 0)]
            extended += all(len(set(t)) > 1 for t in triples)
        assert bool(extended) == (not g or any(inputs))
    return 16


if __name__ == '__main__':
    print('Read-two systems, explicit common means, obstructions, flexible:',
          read_two_controls())
    print('Selector fillings and guarded clause inputs:', guard_check(), guarded_boolean_control())
    print('Read-two hub selections, minimum disjoint pairs and bad test patterns:', hub_controls())
    for n, edges in ((3, list(combinations(range(3), 2))),
                     (4, list(combinations(range(4), 2)))):
        colors = graph_colorings(n, edges)
        assert colors == (6 if n == 3 else 0)
        print('Colors, stable swaps, active sites and rows:', colors, *routed_core(n, edges))
