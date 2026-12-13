"""A numerical lift of the four-role charge circuit to a cubic torus.

Every vertex still sees the three other roles. A wrong marker moves the
unit charge onto one real 01 edge. Each defect solution satisfies every
clause outside the remaining defect's owner.
"""

from itertools import combinations, product

from normalized_cubic_slices_on_a_signed_three_sat_input import Program, direction, holds


def torus(n):
    assert n % 2 == 0 and n >= 4

    def col(v):
        i, j, k = v
        return 2*((i+k) % 2)+((j+k) % 2)

    vertices = list(product(range(n), range(n), range(2)))
    adj = {v: {} for v in vertices}
    for i, j in product(range(n), repeat=2):
        u = (i, j, 0)
        for a, b in ((0, 0), (0, 1), (1, 0)):
            v = ((i+a) % n, (j+b) % n, 1)
            assert col(u) != col(v)
            adj[u][col(v)] = v
            adj[v][col(u)] = u
    assert all(len(neigh) == 3 for neigh in adj.values())
    edges = [(u, v) for u in vertices for v in adj[u].values() if col(u) < col(v)]
    return col, adj, edges


def solve(adj, edges, demand, pins):
    """Return dimension and one actual F3 word, or a component obstruction."""
    remaining = {z: [] for z in adj}
    b = {z: demand.get(z, 0) for z in adj}
    word = dict(pins)
    for u, v in edges:
        if (u, v) in pins:
            b[u] -= pins[u, v]
            b[v] += pins[u, v]
        else:
            remaining[u].append((v, (u, v)))
            remaining[v].append((u, (u, v)))
            word[u, v] = 0
    count = 0
    seen = set()
    for v in adj:
        if v in seen:
            continue
        count += 1
        stack = [v]
        seen.add(v)
        links = []
        while stack:
            i = stack.pop()
            for j, e in remaining[i]:
                if j not in seen:
                    links.append((i, j, e))
                    seen.add(j)
                    stack.append(j)
        for i, j, e in reversed(links):
            word[e] = (b[j]*direction(j, e)) % 3
            b[i] += b[j]
        if b[v] % 3:
            return None, None
    return len(edges)-len(pins)-len(adj)+count, word


class ChargeTorus(Program):
    def __init__(self, n, sign, half):
        self.col, self.adj, self.edges = torus(n)
        col, adj = self.col, self.adj
        self.u, self.v = next((u, v) for u, v in self.edges if (col(u), col(v)) == (2, 3))
        point = adj[self.u][1]
        zero = adj[point][0]
        self.shift_edge = (zero, point)
        self.sign = sign
        self.owner = [None]+[zero]*5
        self.rows, self.where = [], []
        for v in product(range(2), repeat=3):
            if any(v):
                self.put(zero, tuple(-(i+3) if bit else i+3 for i, bit in enumerate(v)))
        self.put(zero, (1, 2 if sign else -2, 3))

        def symbol(o):
            g = tuple(self.new(o) for _ in range(3))
            self.put(o, g)
            for a, b in combinations(g, 2):
                self.put(o, (-a, -b, 3))
            return g

        self.real = {e: symbol(e[0]) for e in self.edges}
        self.shift = symbol(zero)
        for e, g in self.real.items():
            self.put(e[0], (1, g[0], 3))
        for j, z in enumerate(self.real[self.shift_edge]):
            self.put(zero, (1, -z, self.shift[j]))
            self.put(zero, (-1, -z, self.shift[j-1]))
        self.ports = {}
        for v in adj:
            es = sorted([tuple(sorted((v, u), key=col)) for u in adj[v].values()],
                        key=lambda e: col(e[0])+col(e[1]))
            self.ports[v] = es
            syms = [self.shift if e == self.shift_edge and v == zero
                    else self.real[e] for e in es]
            for values in product(range(3), repeat=3):
                if sum(direction(v, e)*x for e, x in zip(es, values)) % 3:
                    self.put(v, tuple(-s[x] for s, x in zip(syms, values)))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(zero, self.rows[0])
        free = [self.new(zero) for _ in range(4*half)]
        self.flips = []
        for i, z in enumerate(free):
            j = i ^ int(i >= 2*half)
            self.flips.append((z, len(self.rows)+j-i))
            self.put(zero, (1, 3, -free[j]))
        self.free = set(free)
        self.names = self.labels()
        actual = self.assignment(dict.fromkeys(self.edges, 0), 0)
        assert all(holds(c, actual) for c in self.rows)
        assert (self.n+len(self.rows)) % 2 == 1

    def assignment(self, colors, active):
        # Can also evaluate a partial list of edges at a queried vertex.
        a = {1: active, 2: self.sign ^ active, 3: 0, 4: 0, 5: 0}
        a.update(dict.fromkeys(self.free, 0))
        for e, v in colors.items():
            for i, x in enumerate(self.real[e]):
                a[x] = int(i == v)
        if self.shift_edge in colors:
            for i, x in enumerate(self.shift):
                a[x] = int(i == (colors[self.shift_edge]-active) % 3)
        return a

    def tags(self, v):
        a, b = [self.real[self.adj[v][i], v] for i in (0, 1)]
        out = {}
        for i, j in product(range(3), repeat=2):
            k = next(k for k, c in enumerate(self.rows) if c[:2] == (-a[i], -b[j])
                     and -c[2] in self.real[self.u, self.v])
            r, = [r for r in range(2*self.n+7*k, 2*self.n+7*k+7)
                  if self.names[r][a[i]] and self.names[r][b[j]]]
            out[i, j] = r
        return out
