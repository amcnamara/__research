"""Check the ternary norm, clock matchgates, and an ordinary subcubic graph compiler."""
from collections import Counter
from itertools import combinations, product


def add(x, y):
    return ((x[0]+y[0]) % 3, (x[1]+y[1]) % 3)


def multiply(x, y):
    a, b = x
    c, d = y
    return ((a*c-b*d) % 3, (a*d+b*c) % 3)


def norm(x):
    return sum(a*a for a in x) % 3


class Graph:
    def __init__(self, size=0):
        self.size = size
        self.edges = []

    def vertices(self, count):
        first = self.size
        self.size += count
        return list(range(first, self.size))

    def edge(self, u, v, weight=1):
        if weight:
            assert u != v
            self.edges.append((u, v, weight))


def equality(graph):
    i, j, k, l, a, b = graph.vertices(6)
    for u, v in ((i,a), (j,a), (a,b), (b,k), (b,l)):
        graph.edge(u, v)
    for u in (i, j):
        for v in (k, l):
            graph.edge(u, v, -1)
    return [i, j, k, l]


def clock(graph, signed):
    p, c, q, center = graph.vertices(4)
    # Exposing the other two leaves one terminal and the center.
    graph.edge(center, p)
    graph.edge(center, c)
    graph.edge(center, q, -1 if signed else 1)
    graph.edge(c, q)
    return [p, c, q]


def attach_copy(output, base):
    vertices = output.vertices(base.size)
    tails = [None, None]
    for u, v, (real, imag) in base.edges:
        if real:
            output.edge(vertices[u], vertices[v], real)
        if not imag:
            continue
        a, b, first, second = equality(output)
        output.edge(vertices[u], a, imag)
        output.edge(vertices[v], b)
        for lane, control in enumerate((first, second)):
            p, c, q = clock(output, lane == 0)
            if tails[lane] is not None:
                output.edge(tails[lane], p)
            output.edge(c, control)
            tails[lane] = q
    return tails


def norm_graph(base):
    out = Graph()
    tails = [v for _ in range(2) for v in attach_copy(out, base)]
    if tails[0] is not None:
        for u, v in zip(tails, equality(out)):
            out.edge(u, v)
    return out


def unweighted_subcubic(graph):
    unweighted = Graph(graph.size)
    for u, v, weight in graph.edges:
        if weight % 3 == 1:
            unweighted.edge(u, v)
        elif weight % 3 == 2:
            a, b, x, y, j, k = unweighted.vertices(6)
            for i, h in ((u,a), (a,x), (v,b), (b,y), (x,y), (y,j), (j,k), (k,x)):
                unweighted.edge(i, h)
    # One distinct connection per port of every split vertex.
    ports = Counter()
    for u, v, _ in unweighted.edges:
        ports[u] += 1
        ports[v] += 1
    multiplicity = Counter(tuple(sorted((u, v))) for u, v, _ in unweighted.edges)
    repeated = {u for edge, times in multiplicity.items() if times > 1 for u in edge}
    out = Graph()
    choices = []
    for u in range(unweighted.size):
        split = ports[u] > 3 or u in repeated
        path = out.vertices(2*ports[u]-1 if split else 1)
        for v, w in zip(path, path[1:]):
            out.edge(v, w)
        choices.append(path[::2] if split else path*ports[u])
    for u, v, _ in unweighted.edges:
        out.edge(choices[u].pop(), choices[v].pop())
    return out


def count(graph, exposed=()):
    # Eliminate edge occupation bits by minimum current neighbor count.
    # Input consists only of small-degree vertex tensors. This checks the raw graph.
    factors, incidence = {}, {}
    serial = 0
    def insert(scope, values):
        nonlocal serial
        index = serial
        serial += 1
        factors[index] = (scope, values)
        for e in scope:
            incidence.setdefault(e, set()).add(index)
    ends = [[] for _ in range(graph.size)]
    for e, (u, v, weight) in enumerate(graph.edges):
        ends[u].append((e, weight))
        ends[v].append((e, 1))
    for v, edges in enumerate(ends):
        scope = tuple(e for e, _ in edges)
        values = [0]*(1 << len(scope))
        if v in exposed:
            values[0] = 1
        else:
            for pos, (_, weight) in enumerate(edges):
                values[1 << pos] = weight % 3
        insert(scope, values)
    while incidence:
        def scope_for(e):
            return set().union(*(factors[i][0] for i in incidence[e]))
        e = min(incidence, key=lambda j: len(scope_for(j)))
        other = tuple(sorted(scope_for(e)-{e}))
        combined = (e,) + other
        bucket = [factors.pop(i) for i in list(incidence[e])]
        for i in list(incidence[e]):
            for j in combined:
                if j != e:
                    incidence[j].discard(i)
        del incidence[e]
        projections = [tuple(combined.index(j) for j in scope) for scope, _ in bucket]
        sums = [0]*(1 << len(other))
        for bits in range(1 << len(combined)):
            total = 1
            for positions, (_, values) in zip(projections, bucket):
                key = sum(((bits >> pos) & 1) << j for j, pos in enumerate(positions))
                total *= values[key]
                if not total:
                    break
            sums[bits >> 1] = (sums[bits >> 1] + total) % 3
        insert(other, sums)
    total = 1
    for scope, values in factors.values():
        assert not scope
        total = total * values[0] % 3
    return total


def gadget_test():
    graph = Graph()
    ports = equality(graph)
    for bits in product(range(2), repeat=4):
        assert count(graph, [v for v, b in zip(ports, bits) if b]) == int(len(set(bits)) == 1)
    for signed in (False, True):
        graph = Graph()
        ports = clock(graph, signed)
        for p, c, q in product(range(2), repeat=3):
            exposed = [v for v, bit in zip(ports, (p, c, q)) if bit]
            expected = (-1)**(signed*p*c) if q == p ^ c else 0
            assert count(graph, exposed) == expected % 3


def compiled_test():
    samples = []
    for real, imag in product(range(3), repeat=2):
        graph = Graph(2)
        graph.edge(0, 1, (real, imag))
        samples.append((graph, (real, imag)))
    graph = Graph(4)
    for u, v, w in ((0, 1, (0,1)), (2, 3, (0,1)), (0, 3, (1,0)), (1, 2, (1,0))):
        graph.edge(u, v, w)
    samples.append((graph, (0,0)))  # theta squared plus one
    graph = Graph(4)
    for u, v, w in ((0, 1, (1,1)), (2, 3, (1,0)), (0, 3, (0,1)), (1, 2, (2,0))):
        graph.edge(u, v, w)
    samples.append((graph, (1,0)))
    graph = Graph(2)
    graph.edge(0, 1, (1,0))
    graph.edge(0, 1, (1,0))
    samples.append((graph, (2,0)))
    sizes = []
    for base, target in samples:
        signed = norm_graph(base)
        raw = unweighted_subcubic(signed)
        degrees = Counter(v for a, b, _ in raw.edges for v in (a,b))
        assert max(degrees.values(), default=0) <= 3
        assert len({(min(u,v), max(u,v)) for u,v,_ in raw.edges}) == len(raw.edges)
        assert all(weight == 1 for _, _, weight in raw.edges)
        assert count(signed) == count(raw) == norm(target)
        sizes.append(raw.size)
    return len(samples), max(sizes)


def parity_ports(graph, size):
    parts = [graph.vertices(min(size, 3)) for _ in range(max(1, size-2))]
    for part in parts:
        for u, v in combinations(part, 2):
            graph.edge(u, v)
    reserved = set()
    for previous, following in zip(parts, parts[1:]):
        graph.edge(previous[-1], following[0])
        reserved.update((previous[-1], following[0]))
    return [v for part in parts for v in part if v not in reserved]


def selector_test():
    comparisons = 0
    for n, rows in ((3, [(0,1,2)]), (4, [(0,1,2), (1,2,3)])):
        graph = Graph(len(rows))
        collector = parity_ports(graph, n + n % 2)
        choices = []
        for i in range(n):
            clauses = [c for c, row in enumerate(rows) if i in row]
            ports = parity_ports(graph, len(clauses)+1)
            for c, port in zip(clauses, ports):
                graph.edge(c, port)
            selector, = graph.vertices(1)
            first = len(graph.edges)
            graph.edge(selector, ports[-1])
            graph.edge(selector, collector[i])
            choices.append((first, first+1))
        words = [s for s in product((-1,1), repeat=n)
                 if all(len({s[i] for i in row}) > 1 for row in rows)]
        for mask in range(1 << n):
            cut = {pair[1 - ((mask >> i) & 1)] for i, pair in enumerate(choices)}
            reduced = Graph(graph.size)
            reduced.edges.extend(edge for k, edge in enumerate(graph.edges) if k not in cut)
            signed = sum((-1)**sum(x == -1 and ((mask >> i) & 1) for i, x in enumerate(s))
                         for s in words)
            assert (count(reduced) * (-1)**len(rows) * 2**n - signed) % 3 == 0
            comparisons += 1
        assert count(graph) == 0  # mask forgotten, all-plus word fails
    return comparisons


def row_weights(n, rows, mask):
    # One incidence spanning tree. Mark a tree edge when its child subtree has odd demand.
    adjacency = [[] for _ in range(n+len(rows))]
    for c, row in enumerate(rows):
        for v in row:
            adjacency[v].append(n+c)
            adjacency[n+c].append(v)
    order, parent = [0], {0: None}
    for v in order:
        for w in adjacency[v]:
            if w not in parent:
                order.append(w)
                parent[w] = v
    assert len(order) == len(adjacency)
    parity = [(mask >> v) & 1 for v in range(n)] + [0]*len(rows)
    chosen = [set() for _ in rows]
    for v in reversed(order[1:]):
        if parity[v]:
            w = parent[v]
            parity[w] ^= 1
            site, clause = sorted((v,w))
            chosen[clause-n].add(site)
    assert not parity[0]
    result = []
    for row, used in zip(rows, chosen):
        if not used:
            result.append(((1,0),)*3)
        else:
            assert len(used) == 2
            pair = sorted(used)
            result.append(tuple((1,1) if v == pair[0] else (2,1) if v == pair[1] else (0,1)
                                for v in row))
    return result


def weighted_omissions(rows, weights):
    parity = 0
    for row in rows:
        for v in row:
            parity ^= 1 << v
    ways = {0: (1,0)}
    for row, values in zip(rows, weights):
        nxt = {}
        for state, coefficient in ways.items():
            for v, w in zip(row, values):
                key = state ^ (1 << v)
                nxt[key] = add(nxt.get(key, (0,0)), multiply(coefficient, w))
        ways = nxt
    return ways.get(parity, (0,0))


def native_test():
    rows = [r for r in combinations(range(6),3) if r[0] < 3 <= r[-1]]
    fano = [tuple((i+j) % 7 for j in (0, 1, 3)) for i in range(7)]
    checks = 0
    for n, formula in ((6, rows), (7, fano)):
        good = [s for s in product((-1,1), repeat=n) if all(len({s[v] for v in r}) == 2 for r in formula)]
        assert len(good) == (2 if n == 6 else 0)
        for mask in range(1 << n):
            if mask.bit_count() % 2:
                continue
            weights = row_weights(n, formula, mask)
            value = weighted_omissions(formula, weights)
            answer = 0
            if good:
                answer = (-1)**sum(s == -1 and (mask >> v) & 1 for v, s in enumerate(good[0]))
            assert norm(value) == answer % 3
            checks += 1
    return checks


if __name__ == '__main__':
    gadget_test()
    print(f"{selector_test()} exact edge-deletion Walsh coefficients on nonrigid instances.")
    samples, largest = compiled_test()
    print(f"32 local signatures and {samples} compiled graph norms checked; largest has {largest} vertices.")
    print(f"{native_test()} even-mask checks on a rigid six-site instance and the Fano NO.")
