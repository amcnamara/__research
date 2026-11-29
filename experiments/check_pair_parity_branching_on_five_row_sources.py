"""Exact pair-query, source-ball and hub controls on signed affine fixtures."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations

from affine_clause_projections import parity, rank, syndrome
from check_outside_rank_for_signed_source_transcripts import indices, loose_triples


def site(v):
    return 1 << (v-1) if v else 0  # Vertex zero is a fixed bit.


def pair(u, v):
    return site(u) ^ site(v)


class SignedPath:
    def __init__(self, h):
        self.rows = loose_triples(h)
        self.n = 2*h+1
        self.charge = sum(((i % 3) != 1) << i for i in range(h))
        # The h+1 core bits are free. Each leaf is its row sign plus two core bits.
        self.forms = [1 << i for i in range(h+1)] + [3 << i for i in range(h)]
        self.offset = self.charge << (h+1)
        assert syndrome(self.offset, self.rows) == self.charge

    def form(self, support):
        value = 0
        for i in indices(support):
            value ^= self.forms[i]
        return value

    def word(self, core):
        return self.offset ^ sum(parity(core & form) << i for i, form in enumerate(self.forms))

    def query_rank(self, supports):
        projected = rank(self.form(s) for s in supports)
        assert projected == rank([*self.rows, *supports])-len(self.rows)
        return projected


def incidence_distances(path):
    adjacency = defaultdict(list)
    for i, row in enumerate(path.rows):
        node = path.n+i
        for v in indices(row):
            adjacency[v].append(node)
            adjacency[node].append(v)
    distances, row_balls = [], []
    for v in range(path.n):
        dist = {v: 0}
        queue = deque([v])
        while queue:
            here = queue.popleft()
            for other in adjacency[here]:
                if other not in dist:
                    dist[other] = 1+dist[here]
                    queue.append(other)
        distances.append(dist)
        row_balls.append(sum(1 << i for i in range(len(path.rows)) if dist[path.n+i] <= 5))
    return distances, row_balls


def separated_controls():
    path = SignedPath(34)
    distances, balls = incidence_distances(path)
    packing_checks = 0
    for i in range(len(path.rows)):
        boundary = component = 0
        for j in range(i, len(path.rows)):
            component |= 1 << j
            boundary ^= path.rows[j]
            assert 3*(j-i+1) <= 4*boundary.bit_count() and boundary.bit_count() >= 3
            for u, v in combinations(indices(boundary), 2):
                if distances[u][v] > 10:
                    assert not balls[u] & balls[v]
                    assert min((balls[x] & component).bit_count() for x in (u, v)) >= 3
                    packing_checks += 1
    # Five separated two-site clusters. A query may use two different clusters.
    bank = [v for i in range(0, 33, 8) for v in (i, 35+i)]
    supports = [1 << v for v in bank] + [(1 << u) | (1 << v) for u, v in combinations(bank, 2)]
    near = {s: sum(1 << v for v in bank if any(distances[x][v] <= 10 for x in indices(s)))
            for s in supports}
    counts = Counter()

    def check(chosen, remaining):
        assert path.query_rank(chosen) == len(chosen)
        forms = [path.form(s) for s in chosen]
        offsets = syndrome(path.offset, chosen)
        for answer in range(1 << len(chosen)):
            augmented = [(f << 1) | (((answer ^ offsets) >> i) & 1) for i, f in enumerate(forms)]
            assert rank(augmented) == len(chosen)
        counts['families'] += 1
        counts['positive_atoms'] += 1 << len(chosen)
        for i, s in enumerate(remaining):
            check(chosen+[s], [q for q in remaining[i+1:] if not q & near[s]])

    check([], supports)
    assert any(distances[u][v] > 10 for u, v in combinations(bank, 2))
    # The clause parity correlates two nearby query groups, each fair on its own.
    close = [pair(1, 2), site(36)]
    assert path.query_rank(close) == 1 and all(path.query_rank([s]) == 1 for s in close)
    return packing_checks, counts


def greedy_controls():
    path = SignedPath(112)
    dist, _ = incidence_distances(path)
    edges = [(j, j+1) for j in range(1, path.n)]
    supports = [pair(*e) for e in edges]
    assert max(Counter(v for e in edges for v in e).values()) == 2
    ball_size = max(sum(row[j] <= 10 for j in range(path.n)) for row in dist)
    kept, forbidden = [], 0
    for s in supports:
        if not s & forbidden:
            kept.append(s)
            forbidden |= sum(1 << j for j in range(path.n) if any(dist[v][j] <= 10 for v in indices(s)))
    assert len(kept) > 1 and len(kept)*2*2*ball_size >= len(edges)
    assert path.query_rank(kept) == len(kept)
    return len(edges), ball_size, len(kept)


def oriented_assignments(edges, word):
    """Enumerate precisely the vertex assignments with the same queried edge answers."""
    graph = defaultdict(list)
    for u, v in edges:
        graph[u].append(v)
        graph[v].append(u)
    names = sorted(set(graph)-{0})
    choices = [word & sum(site(v) for v in names)]
    unseen = set(graph)
    while unseen:
        stack = [unseen.pop()]
        component = set(stack)
        while stack:
            for v in graph[stack.pop()]:
                if v in unseen:
                    unseen.remove(v)
                    component.add(v)
                    stack.append(v)
        if 0 not in component:
            flip = sum(site(v) for v in component)
            choices += [x ^ flip for x in choices]
    return names, choices


def hub_controls():
    path = SignedPath(135)
    core = list(range(1, 131))
    mixed = [v for i in range(1, 66) for v in (i, 136+i)]
    results = []
    for names in (core, mixed):
        left = [(names[0], v) for v in names[1:65]]
        right = [(names[65], v) for v in names[66:130]]
        for edges in (left, left+right, left+[(0, names[0])], left+right+[(names[0], names[65])]):
            degree = Counter(v for e in edges for v in e)
            hubs = {v for v, d in degree.items() if d >= 64}
            assert all(u in hubs or v in hubs for u, v in edges)
            supports = [pair(*e) for e in edges]
            assert rank(supports) == len(edges)
            dq = path.query_rank(supports)
            variables, fills = oriented_assignments(edges, path.word(0x721AC1))
            named = [site(v) for v in variables]
            dn = path.query_rank(named)
            assert len(fills) <= 1 << len(hubs) and 15*dn >= 7*len(named)
            forms = [path.form(s) for s in named]
            viable = 0
            for fill in fills:
                aug = [(f << 1) | parity(s & (fill ^ path.offset)) for f, s in zip(forms, named)]
                viable += rank(aug) == dn
            assert Fraction(viable, 1 << dn) == Fraction(1, 1 << dq)
            assert dq + len(hubs) >= dn
            results.append((len(hubs), len(variables), dq, viable))
    return results


def source_stars():
    width = 64
    results = []
    for copies in (1, 2, 3):
        rows, layer, groups = [], [], []
        for i in range(copies):
            center = site(i+1)
            for j in range(width):
                u = copies + 2*(i*width+j)+1
                layer.append(pair(u, u+1))
                rows.append(center ^ layer[-1])
                groups.append(i)
        # Join successive centers through one fresh leaf without fixing their values.
        for i in range(copies-1):
            rows.append(pair(i+1, i+2) ^ site(copies + 2*copies*width + i+1))
        charge = sum((j % 5 < 2) << j for j in range(len(rows)))
        assert rank(rows+layer)-rank(rows) == copies and rank(layer) == len(layer)
        outcomes = set()
        for centers in range(1 << copies):
            answer = sum((((charge >> j) ^ (centers >> i)) & 1) << j for j, i in enumerate(groups))
            aug = [(r << 1) | ((charge >> j) & 1) for j, r in enumerate(rows)]
            aug += [(q << 1) | ((answer >> j) & 1) for j, q in enumerate(layer)]
            assert rank(aug) == rank(rows+layer)
            outcomes.add(answer)
        assert len(outcomes) == 1 << copies
        results.append((len(layer), len(outcomes)))
    return results


def implied(forest, u, v):
    reached = {u: 0}
    stack = [u]
    while stack:
        here = stack.pop()
        for other, value in forest[here]:
            if other not in reached:
                reached[other] = reached[here] ^ value
                stack.append(other)
    return reached.get(v)


def adaptive_controls():
    path = SignedPath(6)
    leaves = Counter()
    inferred = 0
    for seed in range(1 << 7):
        word = path.word(seed)
        forest = defaultdict(list)
        records = []

        def ask(u, v, sign):
            nonlocal inferred
            raw = parity(word & pair(u, v))
            known = implied(forest, u, v)
            if known is None:
                forest[u].append((v, raw))
                forest[v].append((u, raw))
            else:
                inferred += 1
                assert known == raw
            records.append((u, v, sign, raw ^ sign))
            return raw ^ sign

        a = ask(0, 1, 1)
        b = ask(1, 2+a, a)
        ask(2+a, 0, b)
        if ask(3+a, 5+b, b):
            ask(5+b, 3+a, 1-b)
            c = ask(0, 8+b, 0)
            ask(1, 8+b, c)
        ask(2+a, 2+a, b)
        leaves[tuple(records)] += 1
    for records, count in leaves.items():
        dq = path.query_rank([pair(u, v) for u, v, _, _ in records])
        assert Fraction(count, 128) == Fraction(1, 1 << dq)
    return len(leaves), inferred


if __name__ == '__main__':
    print('Disjoint row-ball checks, separated families and signed atoms', separated_controls())
    print('Low-degree query edges, size of a ten-ball and greedy packing', greedy_controls())
    print('Query hubs, sites, rank and compatible assignments', hub_controls())
    print('Leaf-pair queries and outcomes at degree-64 source stars', source_stars())
    print('Adaptive signed leaves and inferred answers', adaptive_controls())
