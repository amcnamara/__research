"""Proper signed ternaries coupling two odd moving charges.

By default there are 15 distinguished outgoing ports in each graph. The first
demand is b, the last is a constant k, and 13 are freely shared.
Changing the sign of a single literal selects the valid answer.
"""
from itertools import combinations, product

from normalized_cubic_slices_on_a_signed_three_sat_input import Program, direction, holds
from moving_a_ternary_charge_past_a_prescribed_cubic_probe import torus


class Demands(Program):
    def __init__(self, k, h=10, half=24, segments=5, *, spread=None):
        self.k = k
        self.col, self.adj, self.edges = torus(h)
        self.inc = {v: [tuple(sorted((v, w), key=self.col)) for w in near.values()]
                    for v, near in self.adj.items()}
        if spread is None:
            special = [e for e in self.edges if tuple(map(self.col, e)) == (0, 1)][:15]
        else:
            special = []
            for j in range(spread+2):
                i = j % h
                v = i, 2*(j//h)+i % 2, i % 2
                special.append((v, self.adj[v][3]))
                assert self.col(v) == 0
        self.last = len(special)+4
        self.source = dict(zip([1]+list(range(6, self.last+1)), special, strict=True))
        self.pin = {e[0]: i for i, e in self.source.items()}
        assert len(self.pin) == len(special)
        self.rows, self.where, self.owner = [], [], [None]+[0]*self.last
        for v in product(range(2), repeat=3):
            if any(v):
                self.put(0, tuple(-(i+3) if bit else i+3 for i, bit in enumerate(v)))
        self.put(0, (-1, 2, 3))
        self.put(0, (1, -2, 3))
        self.put(0, (self.last if k else -self.last, 3, 4))
        self.prefix, self.real, self.shift = {}, {}, {}

        def group(o, q):
            g = tuple(self.new(o) for _ in range(q))
            for x, y in combinations(g, 2):
                self.put(o, (-x, -y, 3))
            if q == 3:
                self.put(o, g)
            else:
                x = g[0]
                for i, y in enumerate(g[1:-1], start=1):
                    z = self.new(o)
                    self.prefix[g, i] = z
                    for row in ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3)):
                        self.put(o, row)
                    x = z
                self.put(o, (x, g[-1], 3))
                self.put(o, (-x, -g[-1], 3))
            return g

        for q in (3, 5):
            for e in self.edges:
                self.real[q, e] = group((q, e[0]), q)
            for j, e in self.source.items():
                s = self.shift[q, e] = group((q, e[0]), q)
                for i, x in enumerate(self.real[q, e]):
                    self.put((q, e[0]), (j, -x, s[i]))
                    self.put((q, e[0]), (-j, -x, s[i-1]))
            for v, es in self.inc.items():
                ports = [(self.shift[q, e] if v == e[0] and (q, e) in self.shift
                          else self.real[q, e]) for e in es]
                for values in product(range(q), repeat=3):
                    if sum(direction(v, e)*z for e, z in zip(es, values)) % q:
                        self.put((q, v), tuple(-s[j] for s, j in zip(ports, values)))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        self.frees = []
        for _ in range(segments):
            bits = [self.new(0) for _ in range(4*half)]
            rows = {}
            for i in range(len(bits)):
                d = bits[i ^ int(i >= 2*half)]
                rows[d] = len(self.rows)
                self.put(0, (-3, 4, -d))
            self.frees.append([(d, rows[d]) for d in bits])
        self.L = 2*self.n+7*len(self.rows)
        self.m = ((64*self.L-1).bit_length()+1)//2*2
        assert self.m <= half and (self.n+len(self.rows)) % 2 == 1

    def control(self, b, free):
        a = {1: b, 2: b, 3: 0, 4: 0, 5: 0, self.last: self.k}
        a.update(zip(range(6, self.last), free, strict=True))
        return a

    def view(self, q, v, demand, values):
        def put(g, value):
            a.update({x: int(i == value) for i, x in enumerate(g)})
            if q == 5:
                for i in range(1, 4):
                    a[self.prefix[g, i]] = int(value <= i)

        a = {3: 0}
        if v in self.pin:
            a[self.pin[v]] = demand
        for e, value in zip(self.inc[v], values, strict=True):
            put(self.real[q, e], value)
            if v == e[0] and (q, e) in self.shift:
                put(self.shift[q, e], (value-demand) % q)
        return a

    def full(self, control, flows):
        a = dict(control)
        a.update({i: 0 for seg in self.frees for i, _ in seg})
        for q, flow in flows.items():
            for v, edges in self.inc.items():
                local = self.view(q, v, control.get(self.pin.get(v), 0),
                                  (flow[e] for e in edges))
                assert all(a.get(i, x) == x for i, x in local.items())
                a.update(local)
        assert len(a) == self.n
        return a


class FrozenForest:
    """A tree on the complement of at most one vertex.

    Return all off-site edges with the prescribed full site frozen.
    The entire residual imbalance appears at the specified tree root.
    """
    def __init__(self, p, fixed=None):
        self.fixed = fixed
        self.root = next(v for v in p.adj if v != fixed)
        nodes, seen = [self.root], {fixed, self.root}
        self.links = []
        for v in nodes:
            for w in p.adj[v].values():
                if w not in seen:
                    seen.add(w)
                    nodes.append(w)
                    e = tuple(sorted((v, w), key=p.col))
                    self.links.append((v, w, e, direction(w, e)))
        assert len(nodes) == len(p.adj)-int(fixed is not None)
        self.blank = dict.fromkeys(p.edges, 0)
        self.initial = dict.fromkeys(p.adj, 0)

    def complete(self, p, q, controls, colors=()):
        need = self.initial.copy()
        for j, e in p.source.items():
            need[e[0]] = controls[j]
        flow = self.blank.copy()
        if self.fixed is not None:
            for e, z in zip(p.inc[self.fixed], colors, strict=True):
                need[e[0]] -= z
                need[e[1]] += z
                flow[e] = z
            assert not need[self.fixed] % q
        for u, v, e, sign in reversed(self.links):
            flow[e] = (sign*need[v]) % q
            need[u] += need[v]
        assert (need[self.root]-sum(controls[j] for j in p.source)) % q == 0
        return flow, need[self.root] % q
