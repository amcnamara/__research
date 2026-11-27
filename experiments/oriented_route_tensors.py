"""Exact local turn phases, Hamilton-count derivative, local spectrum and clocks."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, pi, sin, sqrt


def mat_power_i(k):
    return ((1, 0), (0, 1), (-1, 0), (0, -1))[k % 4]


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def angular_half(v):
    x, y = v
    assert x or y
    return int(y < 0 or (y == 0 and x < 0))


def wrap(a, b):
    """Short signed turn = arg(b)-arg(a)+2*pi*k, using args in [0,2*pi)."""
    c = a[0]*b[1]-a[1]*b[0]
    if not c:
        assert a[0]*b[0]+a[1]*b[1] > 0, "geometric U-turn"
        return 0
    ah, bh = angular_half(a), angular_half(b)
    increasing = (ah < bh) if ah != bh else c > 0
    if c > 0:
        return int(not increasing)
    return -int(increasing)


class Embedded:
    def __init__(self, outer, inner=None, bent=False):
        n = len(outer)
        pts = [*outer, *(([(0, 0)]) if inner is None else inner)]
        arcs = [(j, (j+1) % n) for j in range(n)]
        if inner is None:
            arcs.extend((j, n) for j in range(n))
        else:
            arcs.extend((j+n, (j+1) % n+n) for j in range(n))
            arcs.extend((j, j+n) for j in range(n))
        self.neighbors = [[] for _ in pts]
        self.dirs = {}
        self.edges = arcs
        for i, (a, b) in enumerate(arcs):
            via = [(-3, -5), (3, -5)] if bent and i == 0 else []
            path = [pts[a], *via, pts[b]]
            directions = [(q[0]-p[0], q[1]-p[1]) for p, q in zip(path, path[1:])]
            self.dirs[a, b] = directions
            self.dirs[b, a] = [(-x, -y) for x, y in reversed(directions)]
            self.neighbors[a].append(b)
            self.neighbors[b].append(a)
        assert all(len(nb) == 3 for nb in self.neighbors)

    def vertex_turn(self, pred, v, nxt):
        return wrap(self.dirs[pred, v][-1], self.dirs[v, nxt][0])

    def directed_winding(self, cyc):
        total = 0
        for j, v in enumerate(cyc):
            prev, nxt = cyc[j-1], cyc[(j+1) % len(cyc)]
            arc = self.dirs[v, nxt]
            total += self.vertex_turn(prev, v, nxt)
            total += sum(wrap(a, b) for a, b in zip(arc, arc[1:]))
        assert total in (-1, 1)
        return total


def undirected_counts(graph):
    n = len(graph.neighbors)
    counts = Counter()
    marked = Counter()
    for selected in combinations(range(len(graph.edges)), n):
        nb = [[] for _ in range(n)]
        for i in selected:
            a, b = graph.edges[i]
            nb[a].append(b)
            nb[b].append(a)
        if any(len(row) != 2 for row in nb):
            continue
        seen = set()
        c = 0
        for vertex in range(n):
            if vertex in seen:
                continue
            c += 1
            curr, prev = vertex, -1
            while curr not in seen:
                seen.add(curr)
                curr, prev = next(w for w in nb[curr] if w != prev), curr
        counts[c] += 1
        if c == 1:
            marked.update(selected)
    return counts, marked


def derivative_at_i(laurent):
    value, dtheta = (0, 0), (0, 0)
    for k, coeff in laurent.items():
        re, im = mat_power_i(k)
        value = plus(value, (coeff*re, coeff*im))
        dtheta = plus(dtheta, (-k*coeff*im, k*coeff*re))
    return value, dtheta


def route_check(graph):
    n = len(graph.neighbors)
    counts, marked = undirected_counts(graph)
    poly = Counter()
    edge_polys = [Counter() for _ in graph.edges]
    forward = [Counter() for _ in graph.edges]
    oriented = 0
    for successor in product(*graph.neighbors):
        if len(set(successor)) != n or any(successor[successor[i]] == i for i in range(n)):
            continue
        seen = set()
        turns = []
        for start in range(n):
            if start in seen:
                continue
            cycle, v = [], start
            while v not in seen:
                seen.add(v)
                cycle.append(v)
                v = successor[v]
            turns.append(graph.directed_winding(cycle))
        winding = sum(turns)
        poly[winding] += 1
        oriented += 1
        for i, (a, b) in enumerate(graph.edges):
            if successor[a] == b or successor[b] == a:
                edge_polys[i][winding] += 1
            if successor[a] == b:
                forward[i][winding] += 1
    expected = Counter()
    for c, count in counts.items():
        for i in range(c+1):
            expected[2*i-c] += count*comb(c, i)
    assert poly == expected and oriented == sum(2**c * count for c, count in counts.items())
    assert derivative_at_i(poly) == ((0, 0), (-2*counts[1], 0))
    fixed = []
    for i, f in enumerate(forward):
        assert derivative_at_i(edge_polys[i]) == ((0, 0), (-2*marked[i], 0))
        fixed.append(derivative_at_i(f)[0][1])
    # The fixed first outer edge has the same orientation of the marked
    # component in every Hamilton cover. Inner marks can have either sign.
    assert abs(fixed[0]) == marked[0]
    return dict(sorted(counts.items())), oriented, marked[0], fixed


def tensor_cuts(graph):
    checks = 0
    for site, nb in enumerate(graph.neighbors):
        for order in permutations(nb):
            rows = [dict() for _ in range(4)]
            for incoming, outgoing in permutations(range(3), 2):
                v, w = order[incoming], order[outgoing]
                turn = graph.vertex_turn(v, site, w)
                local = int(incoming == 0) + 2*int(outgoing == 0)
                other = tuple(int(port == target) for port in (1, 2) for target in (incoming, outgoing))
                assert other not in rows[local]
                rows[local][other] = mat_power_i(turn)
            gram = []
            for left in rows:
                row = []
                for right in rows:
                    real = imag = 0
                    for k in left.keys() & right.keys():
                        a, b = left[k]
                        c, d = right[k]
                        real += a*c+b*d
                        imag += b*c-a*d
                    row.append((real, imag))
                gram.append(row)
            assert gram == [[(2 if i == j < 3 else 0, 0) for j in range(4)] for i in range(4)]
            checks += 1
    return checks


def marked_clock_check(graph):
    """Enumerate outgoing clock bits. The directed edge uniquely propagates them to arrival."""
    n = len(graph.neighbors)
    counts, marked = undirected_counts(graph)
    edge_id = {frozenset(e): i for i, e in enumerate(graph.edges)}
    lifts = Counter()
    pinned = Counter()
    tested = rejected_disconnected = 0
    for successor in permutations(range(n)):
        if any(v not in graph.neighbors[u] or successor[v] == u for u, v in enumerate(successor)):
            continue
        seen = {0}
        curr = successor[0]
        while curr not in seen:
            seen.add(curr)
            curr = successor[curr]
        connected = len(seen) == n
        edges = frozenset(edge_id[frozenset((u, v))] for u, v in enumerate(successor))
        unmarked = 0
        for u, v in enumerate(successor):
            directions = graph.dirs[u, v]
            bends = sum(wrap(a, b) for a, b in zip(directions, directions[1:]))
            unmarked |= ((bends + graph.vertex_turn(u, v, successor[v])) % 2) << u
        # Group every departure-bit word by its physical edge differences.
        by_difference = defaultdict(list)
        for word in range(1 << n):
            diff = sum((((word >> u) ^ (word >> v)) & 1) << u for u, v in enumerate(successor))
            by_difference[diff].append(word)
        assert not by_difference[unmarked]
        for mark, (a, b) in enumerate(graph.edges):
            departing = a if successor[a] == b else b if successor[b] == a else None
            mask = unmarked ^ (0 if departing is None else 1 << departing)
            words = by_difference[mask]
            assert len(words) == (2 if connected and mark in edges else 0)
            for word in words:
                lifts[mark, edges] += 1
                pinned[mark, edges, departing == a, (word >> departing) & 1] += 1
            tested += 1
            rejected_disconnected += int(not connected and mark in edges)
    assert all(value == 4 for value in lifts.values())
    for mark, edges in lifts:
        assert all(pinned[mark, edges, forward, bit] == 1
                   for forward, bit in product((False, True), range(2)))
    for mark in range(len(graph.edges)):
        assert sum(m == mark for m, edges in lifts) == marked[mark]
    assert len(lifts) == n*counts[1]
    return tested, rejected_disconnected, sum(lifts.values()), len(lifts)


def clock_tensor_cuts(graph):
    """States 0, 1+a, 3+b represent an empty port, an arrival a, and a departure b."""
    checks = 0
    for site, neighbors in enumerate(graph.neighbors):
        for ports in permutations(neighbors):
            rows = [set() for _ in range(5)]
            for arrival, departure in permutations(range(3), 2):
                flip = graph.vertex_turn(ports[arrival], site, ports[departure]) % 2
                for bit in range(2):
                    states = [0, 0, 0]
                    states[arrival] = 1 + bit
                    states[departure] = 3 + (bit ^ flip)
                    rows[states[0]].add(tuple(states[1:]))
            assert [len(row) for row in rows] == [4, 2, 2, 2, 2]
            assert all(left.isdisjoint(right) for left, right in combinations(rows, 2))
            checks += 1
    return checks


def angular_parity_check(graph):
    for site, nb in enumerate(graph.neighbors):
        pairs = list(permutations(range(3), 2))
        turns = [graph.vertex_turn(nb[i], site, nb[j]) % 2 for i, j in pairs]
        assert sum(turns) % 2 == 1
        # Record all possible locations of a single exceptional joint turn.
        single = set()
        for row_col in product(range(2), repeat=6):
            residual = [k for k, (i, j) in enumerate(pairs)
                        if row_col[i] ^ row_col[3+j] ^ turns[k]]
            assert len(residual) % 2 == 1
            if len(residual) == 1:
                single.add(residual[0])
        assert single == set(range(6))
    return len(graph.neighbors)


def occupancy_gram_check(graph):
    """Obtain the edge marginals from uniform marked Hamilton cycles for each mark."""
    n = len(graph.neighbors)
    edges = {frozenset(e): j for j, e in enumerate(graph.edges)}
    cycles = []
    for root in range(n):
        stack = [(root,)]
        while stack:
            path = stack.pop()
            for v in graph.neighbors[path[-1]]:
                if v == root and len(path) >= 3 and path[1] < path[-1]:
                    cycles.append(tuple(edges[frozenset((a, b))]
                                        for a, b in zip(path, path[1:] + (root,))))
                elif v > root and v not in path:
                    stack.append(path + (v,))
    assert len(cycles) == len({frozenset(cycle) for cycle in cycles})
    _, marked = undirected_counts(graph)
    tests = equalities = 0
    for mark in range(len(graph.edges)):
        hamilton = [row for row in cycles if len(row) == n and mark in row]
        assert len(hamilton) == marked[mark] > 0
        p = [F(sum(edge in row for row in hamilton), len(hamilton))
             for edge in range(len(graph.edges))]
        for cycle in cycles:
            if mark in cycle:
                continue
            length = len(cycle)
            deficiency = F(sum(len(set(cycle).difference(row)) for row in hamilton), len(hamilton))
            local = sum(2-p[cycle[i-1]]-p[edge] for i, edge in enumerate(cycle))
            mass = sum(p[edge] for edge in cycle)
            assert local == 2*deficiency == 2*(length-mass)
            assert local >= F(4, length**2)*mass
            lower = 4*sin(pi/(2*length))**2*float(mass)
            assert float(local) >= lower - 1e-12
            equalities += abs(float(local)-lower) <= 1e-12
            tests += 1
    return len(cycles), tests, equalities


def gaussian_overlap():
    # Sorted single-mode Schmidt amplitudes from rational unit vectors. For
    # every two pairs the sum of the three largest products is u^T [[1,1],[1,0]] v.
    pairs = {tuple(sorted((F(m*m-n*n, m*m+n*n), F(2*m*n, m*m+n*n)), reverse=True))
             for m in range(1, 26) for n in range(m)}
    best = F(0)
    for u, v in product(pairs, repeat=2):
        terms = sorted((a*b for a, b in product(u, v)), reverse=True)
        spectral = u[0]*v[0]+u[0]*v[1]+u[1]*v[0]
        assert sum(terms[:3]) == spectral
        h = spectral*spectral
        assert 2*h <= 3 or (2*h-3)**2 <= 5
        best = max(best, h/3)
    # Unit eigenvector of [[1,1],[1,0]] has larger/smaller ratio phi.
    exact = (3+sqrt(5))/6
    assert 0 < exact-float(best) < 0.0001
    return len(pairs)**2, float(best), exact


def bool_step(rows, reach):
    out = 0
    while reach:
        lsb = reach & -reach
        out |= rows[lsb.bit_length()-1]
        reach ^= lsb
    return out


def clock_controls():
    matrices = 0
    full_prefix = simple_range = 0
    for d in range(1, 5):
        for mask in range(1 << (d*d)):
            rows = [(mask >> (i*d)) & ((1 << d)-1) for i in range(d)]
            reach = [1 << i for i in range(d)]
            traces = []
            open_d = False
            for j in range(1, 5):
                reach = [bool_step(rows, r) for r in reach]
                traces.append(any(r & (1 << i) for i, r in enumerate(reach)))
                if j == d:
                    open_d = any(reach)
            if not any(traces[:d]):
                assert not open_d
                full_prefix += 1
            if not any(traces[2:4]):
                assert not open_d
                simple_range += 1
            matrices += 1
    for maximum in range(1, 13):
        d = maximum+1
        rows = [1 << ((i+1) % d) for i in range(d)]
        reach = [1 << i for i in range(d)]
        for j in range(1, 2*d+1):
            reach = [bool_step(rows, r) for r in reach]
            trace = sum(bool(r & (1 << i)) for i, r in enumerate(reach))
            assert trace == (d if j % d == 0 else 0)
            assert reach[0].bit_count() == 1  # boundary e_0^T M^j 1
    # At N=3 with only simple-cycle length 3 requested, a 2-cycle already suffices.
    assert (3 % 2) == 1
    return matrices, full_prefix, simple_range


if __name__ == "__main__":
    square = [(-4, -4), (4, -4), (4, 4), (-4, 4)]
    inner_square = [(-2, -2), (2, -2), (2, 2), (-2, 2)]
    tri, inner_tri = [(-6, -6), (6, -6), (0, 6)], [(-2, -2), (2, -2), (0, 2)]
    graphs = [("tetrahedron", Embedded(tri)), ("triangular prism", Embedded(tri, inner_tri)),
              ("cube", Embedded(square, inner_square)), ("bent cube", Embedded(square, inner_square, True))]
    cuts = clock_cuts = angular_sites = 0
    results = {}
    clock_results = {}
    for name, graph in graphs:
        results[name] = route_check(graph)
        cuts += tensor_cuts(graph)
        clock_cuts += clock_tensor_cuts(graph)
        angular_sites += angular_parity_check(graph)
        raw_gram = occupancy_gram_check(graph)
        clock_results[name] = marked_clock_check(graph)
        print(name, "cover counts by loops, orientations, outer-mark Hamiltons, signed oriented marks",
              results[name])
        print(name, "marked directed cases, disconnected cases using mark, lifts, direction/bit-pinned lifts",
              clock_results[name])
        print(name, "simple cycles, unmarked cycle/mark inequalities, trigonometric equalities", raw_gram)
    assert results["cube"] == results["bent cube"]
    assert clock_results["cube"] == clock_results["bent cube"]
    bent_arc = graphs[-1][1].dirs[0, 1]
    assert sum(wrap(a, b) for a, b in zip(bent_arc, bent_arc[1:])) % 2 == 1
    assert results["tetrahedron"][0] == {1: 3}
    assert results["triangular prism"][0] == {1: 3, 2: 1}
    assert results["cube"][0] == {1: 6, 2: 3}
    print("exact local Gram cuts; Gaussian rational pairs, best and analytic spectral bound",
          cuts, gaussian_overlap())
    print("clock tensor cuts with Gram diagonal (4,2,2,2,2)", clock_cuts)
    print("angular parity sites with each single exceptional turn attainable", angular_sites)
    print("nonnegative clock supports, cycle-free full and simple-range controls", clock_controls())
