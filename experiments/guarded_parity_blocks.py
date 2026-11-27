"""Exact expectations and physical recovery for affinely guarded parity graphs."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


def bit(mask, y):
    return (mask & y).bit_count() % 2


def linear_count(n, rows):
    pivots = {}
    for m, b in rows:
        while m:
            i = m.bit_length()-1
            if i not in pivots:
                pivots[i] = (m, b)
                break
            u, v = pivots[i]
            m, b = m ^ u, b ^ v
        if not m and b:
            return 0
    return 1 << (n-len(pivots))


@dataclass(frozen=True)
class Edge:
    u: int
    v: int
    guard: tuple
    sign: tuple
    weight: int = 1

    def active(self, y):
        return all(bit(m, y) == b for m, b in self.guard)

    def rhs(self, y):
        return bit(self.sign[0], y) ^ self.sign[1]


def graph_blocks(edges):
    """Vertex-biconnected edge sets, with separate self-loops and true bridges."""
    adj = defaultdict(list)
    blocks = []
    for i, e in enumerate(edges):
        if e.u == e.v:
            blocks.append((i,))
        else:
            adj[e.u].append((i, e.v))
            adj[e.v].append((i, e.u))
    seen, low, stack = {}, {}, []

    def visit(u, parent):
        seen[u] = low[u] = len(seen)
        for i, v in adj[u]:
            if i == parent:
                continue
            if v not in seen:
                stack.append(i)
                visit(v, i)
                low[u] = min(low[u], low[v])
                if low[v] >= seen[u]:
                    ids = []
                    while True:
                        ids.append(stack.pop())
                        if ids[-1] == i:
                            break
                    blocks.append(tuple(sorted(ids)))
            elif seen[v] < seen[u]:
                stack.append(i)
                low[u] = min(low[u], seen[v])

    for u in list(adj):
        if u not in seen:
            visit(u, None)
    assert sorted(i for block in blocks for i in block) == list(range(len(edges)))
    return sorted(blocks)


@dataclass(frozen=True)
class Chain:
    vertices: tuple
    ids: tuple
    guard: tuple
    sign: tuple
    weight: int


def suppress(edges, block):
    incidence = defaultdict(list)
    for i in block:
        e = edges[i]
        incidence[e.u].append(i)
        incidence[e.v].append(i)
    ends = {u for u, inc in incidence.items() if len(inc) != 2}
    if not ends:
        ends.add(min(incidence))
    used, chains = set(), []
    for start in sorted(ends):
        for first in incidence[start]:
            if first in used:
                continue
            vertices, path = [start], []
            i = first
            while True:
                e = edges[i]
                u = vertices[-1]
                v = e.v if u == e.u else e.u
                path.append(i)
                used.add(i)
                vertices.append(v)
                if v in ends:
                    break
                i = next(j for j in incidence[v] if j != i)
            sm, sc = 0, 0
            for j in path:
                sm ^= edges[j].sign[0]
                sc ^= edges[j].sign[1]
            chains.append(Chain(tuple(vertices), tuple(path), tuple(row for j in path for row in
                                edges[j].guard), (sm, sc), min(edges[j].weight for j in path)))
    assert used == set(block)
    return chains


def auxiliary_min(chains, status):
    verts = sorted({p for c in chains for p in (c.vertices[0], c.vertices[-1])})
    best = None
    for signs in product(range(2), repeat=len(verts)-1):
        h = dict(zip(verts, (0, *signs)))
        loss = sum(c.weight for c, s in zip(chains, status)
                   if s != -1 and h[c.vertices[0]] ^ h[c.vertices[-1]] != s)
        if best is None or loss < best[0]:
            best = loss, h
    return best


def status_count(n, prefix, chains, status):
    flat = list(prefix)
    open_flats = []
    for c, s in zip(chains, status):
        if s == -1:
            open_flats.append(c.guard)
        else:
            flat.extend(c.guard)
            flat.append((c.sign[0], c.sign[1] ^ s))
    tally = 0
    # Indicator of an open chain is one minus its intact flat.
    for mask in range(1 << len(open_flats)):
        rows = flat+[row for j, guard in enumerate(open_flats) if mask >> j & 1 for row in guard]
        tally += (-1)**mask.bit_count()*linear_count(n, rows)
    assert tally >= 0
    return tally


def predicted(n, prefix, blocks):
    den = linear_count(n, prefix)
    assert den
    numerator = 0
    for chains in blocks:
        total = 0
        for status in product((-1, 0, 1), repeat=len(chains)):
            cnt = status_count(n, prefix, chains, status)
            total += cnt
            if cnt:
                numerator += cnt*auxiliary_min(chains, status)[0]
        assert total == den
    return Fraction(numerator, den)


def ready_graph(edges):
    return [suppress(edges, ids) for ids in graph_blocks(edges)]


def lift(edges, blocks, y):
    adjacency = defaultdict(list)
    total = 0
    for chains in blocks:
        status = [bit(c.sign[0], y) ^ c.sign[1] if all(bit(m, y) == b for m, b in c.guard)
                  else -1 for c in chains]
        score, h = auxiliary_min(chains, status)
        total += score
        for chain, s in zip(chains, status):
            start, last = chain.vertices[0], chain.vertices[-1]
            rhs = [edges[i].rhs(y) for i in chain.ids]
            if (sum(rhs) % 2) != (h[start] ^ h[last]):
                pivot = (next(i for i, j in enumerate(chain.ids) if not edges[j].active(y))
                         if s == -1 else min(range(len(rhs)), key=lambda i: edges[chain.ids[i]].weight))
                rhs[pivot] ^= 1
            for a, b, v in zip(chain.vertices, chain.vertices[1:], rhs):
                adjacency[a].append((b, v))
                adjacency[b].append((a, v))
    # Match the orientations at shared articulation vertices.
    phases = {}
    for site in adjacency:
        if site in phases:
            continue
        phases[site] = 0
        queue = [site]
        while queue:
            u = queue.pop()
            for v, r in adjacency[u]:
                if v in phases:
                    assert phases[v] == phases[u] ^ r
                else:
                    phases[v] = phases[u] ^ r
                    queue.append(v)
    actual = sum(e.weight for e in edges if e.active(y) and phases[e.u] ^ phases[e.v] != e.rhs(y))
    assert actual == total
    return total, phases


def opt_by_physical_words(n, edges):
    nv = 1+max(max(e.u, e.v) for e in edges)
    incidence = [sum(1 << i for i, e in enumerate(edges) if (e.u == v) != (e.v == v))
                 for v in range(nv)]
    values = [0]*(1 << nv)
    for h in range(1, 1 << nv):
        lsb = h & -h
        values[h] = values[h ^ lsb] ^ incidence[lsb.bit_length()-1]
    uniform = all(e.weight == 1 for e in edges)
    out = []
    for y in range(1 << n):
        active = sum(1 << i for i, e in enumerate(edges) if e.active(y))
        rhs = sum(1 << i for i, e in enumerate(edges) if e.rhs(y))
        if uniform:
            best = min(((mask ^ rhs) & active).bit_count() for mask in values)
        else:
            best = min(sum(e.weight for i, e in enumerate(edges) if ((mask ^ rhs) & active) >> i & 1)
                       for mask in values)
        out.append(best)
    return out, len(values)*len(out)


def greedy(n, prefix, blocks):
    start = predicted(n, prefix, blocks)
    running = start
    for j in range(n):
        options = []
        for b in (0, 1):
            child = (*prefix, (1 << j, b))
            if linear_count(n, child):
                options.append((predicted(n, child, blocks), b, child))
        running_new, _, prefix = min(options)
        assert running_new <= running
        running = running_new
    y = sum(b << j for j, (_, b) in enumerate(prefix[-n:]))
    return start, y, running


def fixed_forest(n, edges, forest, prefix):
    den = linear_count(n, prefix)
    adj = defaultdict(list)
    for i in forest:
        e = edges[i]
        adj[e.u].append((e.v, i))
        adj[e.v].append((e.u, i))

    def path(u, v, prev=None):
        if u == v:
            return ()
        for w, i in adj[u]:
            if w == prev:
                continue
            rest = path(w, v, u)
            if rest is not None:
                return (i, *rest)
        return None

    per_edge = []
    for i, e in enumerate(edges):
        route = path(e.u, e.v)
        guarded = list(prefix)+list(e.guard)
        activated = linear_count(n, guarded)
        signed = 0
        if route is not None:
            mask, offset = e.sign
            for j in route:
                guarded.extend(edges[j].guard)
                mask ^= edges[j].sign[0]
                offset ^= edges[j].sign[1]
            signed = (linear_count(n, guarded+[(mask, offset)])
                      - linear_count(n, guarded+[(mask, offset ^ 1)]))
        per_edge.append(Fraction(activated-signed, 2*den))
    # Independent fair component signs are exactly uniform over all words satisfying
    # the active forest equalities. Enumerate that conditional law separately for each y.
    nv = 1+max(max(e.u, e.v) for e in edges)
    reference = [Fraction(0) for e in edges]
    for y in range(1 << n):
        if not all(bit(m, y) == b for m, b in prefix):
            continue
        counts = [0]*len(edges)
        roots = 0
        for h in range(1 << nv):
            fails = [e.active(y) and (bit((1 << e.u) ^ (1 << e.v), h) != e.rhs(y)) for e in edges]
            if any(fails[j] for j in forest):
                continue
            roots += 1
            counts = [c+int(w) for c, w in zip(counts, fails)]
        for i, c in enumerate(counts):
            reference[i] += Fraction(c, roots*den)
    assert per_edge == reference
    return sum(p*e.weight for p, e in zip(per_edge, edges))


def graph_controls():
    # Three paths between 0 and 1. The parallel pair, triangle, loop and bridge
    # attach at vertices 1, 4, 6 and 5. Several guards share a non-coordinate row.
    edges = [
        Edge(0, 1, ((3, 0),), (1, 1), 5),
        Edge(0, 2, ((2, 0),), (1, 0), 3), Edge(2, 1, (), (6, 1), 2),
        Edge(0, 3, (), (3, 0), 7), Edge(3, 1, ((4, 0),), (0, 0), 1),
        Edge(1, 4, ((3, 0),), (2, 0), 4), Edge(1, 4, (), (1, 1), 2),
        Edge(4, 5, ((2, 0),), (4, 1), 6), Edge(5, 6, ((1, 0),), (2, 0), 3),
        Edge(6, 4, (), (0, 0), 4), Edge(5, 7, (), (2, 1), 9),
        Edge(6, 6, ((3, 0),), (1, 1), 2),
        Edge(7, 7, ((3, 0), (3, 1)), (0, 1), 11)]
    ids = graph_blocks(edges)
    assert ids == [(0, 1, 2, 3, 4), (5, 6), (7, 8, 9), (10,), (11,), (12,)]
    blocks = ready_graph(edges)
    assert list(map(len, blocks)) == [3, 1, 1, 1, 1, 1]
    assert all(blocks[i][0].vertices[0] == blocks[i][0].vertices[-1] for i in (1, 2, 4, 5))
    actual, physical = opt_by_physical_words(3, edges)
    assert [lift(edges, blocks, y)[0] for y in range(8)] == actual
    prefixes = [()]
    for k in range(1, 4):
        prefixes.extend(tuple((1 << j, b >> j & 1) for j in range(k)) for b in range(1 << k))
    prefixes += [((3, 0),), ((5, 1),), ((3, 1), (5, 0)), ((7, 0), (3, 1))]
    forest = (0, 1, 3, 5, 7, 8, 10)
    checked = 0
    for prefix in prefixes:
        vals = [v for y, v in enumerate(actual) if all(bit(m, y) == b for m, b in prefix)]
        assert predicted(3, prefix, blocks) == Fraction(sum(vals), len(vals))
        assert fixed_forest(3, edges, forest, prefix) >= predicted(3, prefix, blocks)
        checked += 1
    trace = greedy(3, (), blocks)
    mean = fixed_forest(3, edges, forest, ())
    assert actual == [8, 1, 0, 2, 6, 0, 0, 2]
    assert trace == (Fraction(19, 8), 5, 0) and mean == Fraction(21, 4)
    # Zero weights and a non-coordinate initial slice do not affect the recovery rule.
    free_loop = [Edge(0, 0, (), (0, 1), 0)]
    assert lift(free_loop, ready_graph(free_loop), 0)[0] == 0
    assert greedy(3, ((3, 1),), blocks)[2] == 0
    return physical, checked, actual, trace, mean


def clause_edges(clauses, flower):
    edges = []
    rows = []
    for i, clause in enumerate(clauses):
        vertices = (0, 2*i+1, 2*i+2) if flower else (i, i+1, len(clauses)+1+i)
        for j, (v, sign) in enumerate(clause):
            a, b = vertices[j], vertices[(j+1) % 3]
            parity = int(j == 2)
            edges.append(Edge(a, b, ((1 << v, sign),), (0, parity)))
            # The two printed proper ternaries forbid precisely the guarded wrong XORs.
            for va in range(2):
                rows.append((v, a, b, sign, va, va ^ parity ^ 1))
    return edges, rows


def clause_corpus(n, clauses, flower):
    edges, rows = clause_edges(clauses, flower)
    blocks = ready_graph(edges)
    assert len(blocks) == len(clauses) and all(len(block) == 1 for block in blocks)
    actual, physical = opt_by_physical_words(n, edges)
    old = [sum(all((y >> v) & 1 == s for v, s in clause) for clause in clauses)
           for y in range(1 << n)]
    assert actual == old
    for y in range(1 << n):
        score, phases = lift(edges, blocks, y)
        raw = sum(((y >> v) & 1, phases[a], phases[b]) == (sv, sa, sb)
                  for v, a, b, sv, sa, sb in rows)
        assert raw == score == old[y]
    # Verify the printed ternary cost on every local assignment, including wrong helpers.
    for e, pair in zip(edges, zip(rows[::2], rows[1::2])):
        for yb, ha, hb in product(range(2), repeat=3):
            truth = sum((yb, ha, hb) == tuple(row[3:]) for row in pair)
            assert truth == (yb == e.guard[0][1] and ha ^ hb != e.sign[1])
    trace = greedy(n, (), blocks)
    assert trace[0] == Fraction(sum(old), len(old)) and trace[2] == old[trace[1]]
    degree = Counter()
    for v, a, b, *_ in rows:
        degree["y", v] += 1
        degree["h", a] += 1
        degree["h", b] += 1
    if not flower:
        assert max(d for (typ, _), d in degree.items() if typ == "h") <= 8
    return physical, max(degree.values()), trace


if __name__ == "__main__":
    print("mixed graph physical words, prefix checks, optima, greedy, fixed-tree mean",
          graph_controls())
    shared = [((0, 0), (1, 1), (2, 0)), ((0, 1), (1, 0), (3, 1)),
              ((1, 0), (2, 0), (3, 1))]
    flower = clause_corpus(4, shared, True)
    assert flower[2] == (Fraction(3, 8), 4, 0)
    print("shared-root flower, physical words, max raw occurrence and greedy", flower)
    allcorners = [tuple((j, (corner >> j) & 1) for j in range(3)) for corner in range(8)]
    for name, formulas in (("unique YES", allcorners[:5]+allcorners[6:]), ("gap NO", allcorners)):
        result = clause_corpus(3, formulas, False)
        assert result[2] == ((Fraction(7, 8), 5, 0) if name == "unique YES" else (1, 0, 1))
        print(name, "bounded-degree triangle chain, words, max occurrence and greedy", result)
