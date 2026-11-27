"""Exact seed-relative owner/slot matching, sharp planar splitting and the one-edge trap."""
from collections import defaultdict, deque
from itertools import combinations, product


class Union:
    def __init__(self, sites):
        self.parent = {s: s for s in sites}

    def root(self, s):
        while s != self.parent[s]:
            self.parent[s] = self.parent[self.parent[s]]
            s = self.parent[s]
        return s

    def merge(self, v, w):
        self.parent[self.root(v)] = self.root(w)


def solutions(rows, pinned=()):
    """Tiny independent reference with unit propagation."""
    sites = {v for row in rows for v in row}
    def visit(bits):
        changed = True
        while changed:
            changed = False
            for row in rows:
                ones = sum(bits.get(v, 0) for v in row)
                free = [v for v in row if v not in bits]
                if ones > 1 or (not ones and not free):
                    return
                if free and (ones or len(free) == 1):
                    bits.update((v, int(not ones)) for v in free)
                    changed = True
        if len(bits) == len(sites):
            yield frozenset(v for v in bits if bits[v])
        else:
            v = min(sites - bits.keys())
            for b in range(2):
                yield from visit({**bits, v: b})
    yield from visit(dict(pinned))


def compress(rows, seed):
    owners = defaultdict(list)
    sides = {v for row in rows for v in row} - seed
    uf = Union(sides)
    comp = defaultdict(list)
    forced = set()
    for row in rows:
        a, = seed.intersection(row)
        u, v = [w for w in row if w != a]
        owners[a].append((u, v))
    for a, edges in owners.items():
        graph = defaultdict(set)
        for u, v in edges:
            graph[u].add(v)
            graph[v].add(u)
        color = {}
        for root in graph:
            if root in color:
                continue
            color[root] = 0
            q = deque([root])
            first = [None, None]
            odd = False
            while q:
                u = q.popleft()
                c = color[u]
                if first[c] is None:
                    first[c] = u
                uf.merge(u, first[c])
                for v in graph[u]:
                    if v in color:
                        odd |= c == color[v]
                    else:
                        color[v] = c ^ 1
                        q.append(v)
            assert None not in first
            comp[a].append(first)
            if odd:
                forced.update(graph)
    pairs = {a: [(uf.root(u), uf.root(v)) for u, v in pp] for a, pp in comp.items()}
    zeros = {uf.root(v) for v in forced}
    for a, pp in pairs.items():
        if any(u == v for u, v in pp):
            zeros.update(v for pair in pp for v in pair)
    while True:
        old = len(zeros)
        for pp in pairs.values():
            if any(u in zeros and v in zeros for u, v in pp):
                zeros.update(v for pair in pp for v in pair)
        if len(zeros) == old:
            break
    groups = {}
    for a, pp in pairs.items():
        opts = {tuple(sorted(set(p) - zeros)) for p in pp}
        groups[a] = [] if () in opts else sorted(opts)
    return {v: uf.root(v) for v in sides}, groups, zeros


def slot_words(rows, seed):
    classes, groups, _ = compress(rows, seed)
    contacts = defaultdict(list)
    required = set()
    slack = defaultdict(list)
    for a, pp in groups.items():
        if len(pp) > 2:
            raise ValueError('large owner')
        for j, pair in enumerate(pp):
            for x in pair:
                contacts[x].append((a, j))
        if len(pp) == 2:
            required.update([(a, 0), (a, 1)])
            slack[a] = [(a, 0), (a, 1)]
    choices = []
    for v, loc in contacts.items():
        if len(loc) > 2:
            raise ValueError('large side')
        choices.append((v, set(loc)))
    choices += [(None, set(loc)) for loc in slack.values()]

    def rec(i, used, chosen):
        if i == len(choices):
            if required <= used:
                selected = {v for v, x in classes.items() if x in chosen}
                yield frozenset(selected | {a for a, pp in groups.items()
                                            if not any(x in chosen for p in pp for x in p)})
            return
        v, footprint = choices[i]
        yield from rec(i + 1, used, chosen)
        if footprint.isdisjoint(used):
            yield from rec(i + 1, used | footprint, chosen | ({v} if v else set()))
    return set(rec(0, set(), set()))


def fisher_check():
    old = list(combinations(range(4), 2))
    rows, seed = [], {f'a{e}' for e in range(6)}
    triangle = {v: [] for v in range(4)}
    for v in range(4):
        spokes = [e for e, pair in enumerate(old) if v in pair]
        for i, j in combinations(spokes, 2):
            triangle[v].append((i, j, f'x{v}-{i}-{j}'))
        for e in spokes:
            x, y = [s for i, j, s in triangle[v] if e in (i, j)]
            rows.append((f'a{e}', x, y))
    words = set(solutions(rows))
    assert words == slot_words(rows, seed) and len(words) == 8
    for v in triangle:
        assert all(sum(x in w for w in words) == 2 for _, _, x in triangle[v])
    for w in words:
        unused = set(range(6)) - {int(a[1:]) for a in seed & w}
        assert all(sum(v in old[e] for e in unused) in (0, 2) for v in range(4))
    # Length-three paths increase each owner's degree to six and keep the full fiber.
    large = []
    for i, (a, x, y) in enumerate(rows):
        path = [x, f'p{i}', f'q{i}', y]
        large.extend((a, u, v) for u, v in zip(path, path[1:]))
    lifted = slot_words(large, seed)
    assert lifted == set(solutions(large))
    sites = {v for row in rows for v in row}
    assert {w & sites for w in lifted} == words
    return len(rows), len(large), len(words)


class Build:
    def __init__(self):
        self.rows, self.seed, self.i = [], set(), 0

    def fresh(self, role='x'):
        self.i += 1
        return f'{role}{self.i}'

    def owner(self):
        a = self.fresh('a')
        self.seed.add(a)
        return a

    def zero(self):
        a = self.owner()
        x, y, z = (self.fresh() for _ in range(3))
        self.rows.extend([(a, x, y), (a, y, z), (a, z, x)])
        return z

    def split(self, ends, hubs):
        if len(ends) <= 2:
            single = self.fresh()
            return [single] * len(ends)
        if hubs:
            chain = [self.fresh() for _ in range(len(ends) - 2)]
            for u, v in zip(chain, chain[1:]):
                a = self.owner()
                self.rows.extend((a, x, self.zero()) for x in (u, v))
            return [chain[0], *chain, chain[-1]]
        wires = [self.fresh() for _ in ends]
        first = wires[0]
        for j in range(1, len(wires) - 1):
            last = j == len(wires) - 2
            third = wires[-1] if last else self.fresh()
            a = self.owner()
            self.rows.extend((a, e, self.zero()) for e in (first, wires[j], third))
            first = third
        return wires


def split_bound(rows, seed, hubs):
    gen = Build()
    uses = defaultdict(list)
    for i, row in enumerate(rows):
        for x in row:
            uses[x].append(i)
    names, representatives = {}, {}
    for x, loc in uses.items():
        bits = gen.split(loc, hubs)
        representatives[x] = bits[0]
        names.update(((x, i), v) for i, v in zip(loc, bits))
    for i, row in enumerate(rows):
        a, = seed.intersection(row)
        b, c = [x for x in row if x != a]
        owner = gen.owner()
        gen.rows.extend([(owner, names[b, i], names[c, i]), (owner, names[a, i], gen.zero())])
    _, groups, _ = compress(gen.rows, gen.seed)
    contacts = defaultdict(int)
    for pp in groups.values():
        assert len(pp) <= (2 if hubs else 3)
        for pair in pp:
            for v in pair:
                contacts[v] += 1
    assert max(contacts.values()) <= (3 if hubs else 2)
    lifted = list(solutions(gen.rows))
    decoded = [frozenset(x for x, v in representatives.items()
                         if (v in w) != (x in seed)) for w in lifted]
    assert len(lifted) == len(set(decoded)) and set(decoded) == set(solutions(rows))
    assert gen.seed in lifted
    return len(gen.rows), len(lifted), max(map(len, groups.values())), max(contacts.values())


def single_bad_edge(rows):
    result = [('G', 'T', 'Zb'), ('G', 'T', 'Zc'), ('Ta', 'Zb', 'Zc')]
    colors = {'G': 'A', 'T': 'B', 'Zb': 'B', 'Zc': 'C', 'Ta': 'A'}
    sites = sorted({v for row in rows for v in row})
    for s in sites:
        a, b, c, u, v = [f'{k}_{s}' for k in ('A', 'B', 'C', 'U', 'V')]
        colors.update({a:'A', b:'B', c:'C', u:'C', v:'A'})
        result.extend([('G', b, u), (a, 'Zb', u), (v, b, 'Zc'), (v, 'Zb', c)])
    result.extend((f'A_{x}', f'B_{y}', f'C_{z}') for x, y, z in rows)
    assert sum(len({colors[x] for x in r}) != 3 for r in result) == 1
    words = list(solutions(result))
    dummy = frozenset(x for x in colors if colors[x] == 'A')
    assert [w for w in words if 'T' not in w] == [dummy]
    active = [frozenset(x for x in sites if f'B_{x}' in w) for w in words if 'T' in w]
    assert len(set(active)) == len(active) and set(active) == set(solutions(rows))
    return len(result), len(active)


def exhaustive_slots():
    pairs = list(combinations('wxyz', 2))
    checked = total = 0
    for left, right in product(range(1, 1 << len(pairs)), repeat=2):
        rows = [(a, u, v) for a, mask in [('A', left), ('B', right)]
                for i, (u, v) in enumerate(pairs) if mask >> i & 1]
        try:
            actual = slot_words(rows, {'A', 'B'})
        except ValueError:
            continue
        assert actual == set(solutions(rows))
        checked += 1
        total += len(actual)
    return checked, total


if __name__ == '__main__':
    star = [('A', 'q', 'r'), ('B', 'q', 's'), ('C', 'q', 't'), ('A', 'p', 's')]
    neg = list(combinations('abcd', 3))
    print('tetrahedral Fisher rows, inflated rows, compatible words', fisher_check())
    print('independent small slot enumerations and total words verified', exhaustive_slots())
    for hubs in (False, True):
        extra = [*star, ('D', 'q', 'u')]
        print('planar fanout rows, words, owner groups and option contacts',
              split_bound(extra, {'A', 'B', 'C', 'D'}, hubs))
    print('single bad edge positive and negative controls', single_bad_edge(star), single_bad_edge(neg))
