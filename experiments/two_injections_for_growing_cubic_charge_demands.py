"""An interval of feasible Hamming weights, with no counter on that weight.

Two sets of named tokens choose sites of opposite signs. Only a pairwise
exclusion at a site reads two tokens. The provisional pair of defect
locations can move as more local records are opened.
"""
from collections import Counter
from itertools import combinations, product

from shared_demand_sites_in_two_cubic_charge_graphs import Demands
from normalized_cubic_slices_on_a_signed_three_sat_input import holds, direction


class Injections(Demands):
    def __init__(self, bit, k=15):
        assert k > 0 and k % 15 == 0
        self.size = k
        self.t = t = k//4
        self.h = h = 2*((3*(t+3)+1)//2)
        self.nsites = n = 2*k+13
        assert 2*(2*t+6)**2 < h*h
        m = 32+4*k.bit_length()
        super().__init__(bit, h, m, t+4, spread=n)
        assert max(Counter(e[0][0] for e in self.source.values()).values()) <= 4
        self.edge_bits, self.prefix_bits, self.token = {}, {}, {}
        self.first_token = self.n+1
        self.begin = len(self.rows)
        self.exclude = {}
        self.links = {}
        self.privates = {}
        for label in product((0, 1), range(k)):
            s, token = label
            bits = tuple(self.new(0) for _ in range(n))
            self.edge_bits[label] = bits
            self.token.update(dict.fromkeys(bits, label))
            prefixes = []
            x = bits[0]
            for j, y in enumerate(bits[1:-1], start=1):
                z = self.new(0)
                self.token[z] = label
                prefixes.append(z)
                self.privates[label, j] = len(self.rows)
                for c in ((x, y, -z), (-x, z, 3), (-y, z, 3), (-x, -y, 3)):
                    self.put(0, c)
                x = z
            self.prefix_bits[label] = tuple(prefixes)
            self.put(0, (x, bits[-1], 3))
            self.put(0, (-x, -bits[-1], 3))
            for i, x in enumerate(bits):
                self.links[label, i] = len(self.rows)
                self.put(0, (-x, (6+i) if s else -(6+i), 3))
        for s in (0, 1):
            for a, b in combinations(range(k), 2):
                for i in range(n):
                    self.exclude[s, a, b, i] = len(self.rows)
                    self.put(0, (-self.edge_bits[s, a][i], -self.edge_bits[s, b][i], 3))
        if (self.n+len(self.rows)) % 2 == 0:
            self.put(0, self.rows[0])
        self.L = 2*self.n+7*len(self.rows)
        self.m = ((64*self.L-1).bit_length()+1)//2*2
        assert self.m <= m and (self.n+len(self.rows)) % 2 == 1

    def positions(self, values, frozen):
        pos = dict(frozen)
        for s in (0, 1):
            remain = set(i for i, val in enumerate(values) if val == s)-set(pos.values())
            for j in range(self.size):
                if (s, j) not in pos:
                    v = min(remain)
                    remain.remove(v)
                    pos[s, j] = v
                assert values[pos[s, j]] == s
        assert len(pos) == len(set(pos.values())) == 2*self.size
        return pos

    def decorate(self, b, values, pos):
        a = self.control(b, values)
        for t, i in pos.items():
            a.update({z: int(i == j) for j, z in enumerate(self.edge_bits[t])})
            a.update({z: int(i <= j) for j, z in enumerate(self.prefix_bits[t], 1)})
        return a

    def reservation(self, scope, pos):
        scope = tuple(scope)
        tokens = {self.token[j] for j in scope if j in self.token}
        colors = {j-6 for j in scope if 6 <= j < self.last}
        colors.update(pos[t] for t in tokens)
        assert len(tokens) <= 2 and len(colors) <= 2
        return tokens, colors


def fit(p, q, controls, fixed, given, root):
    """Rebalance in the residual giant, retaining every earlier incidence."""
    need = dict.fromkeys(p.adj, 0)
    for i, e in p.source.items():
        need[e[0]] = controls[i]
    flow = given.copy()
    for (u, v), amount in flow.items():
        need[u] -= amount
        need[v] += amount
    assert root not in fixed
    seen, queue, tree = {root}, [root], []
    for u in queue:
        for v in p.adj[u].values():
            if v in fixed or v in seen:
                continue
            queue.append(v)
            seen.add(v)
            tree.append((u, v, tuple(sorted((u, v), key=p.col))))
    assert len(seen)*2 > len(p.adj)
    assert all(val % q == 0 for v, val in need.items() if v not in seen)
    for u, v, e in reversed(tree):
        flow[e] = (flow[e]+direction(v, e)*need[v]) % q
        need[u] += need[v]
    assert all(flow[e] == given[e] for v in fixed for e in p.inc[v])
    assert (need[root]-sum(controls[i] for i in p.source)) % q == 0
    return flow


class Replies:
    def __init__(self, p):
        self.p = p
        self.b = 1-p.k
        self.x = [1]*(p.size+6)+[0]*(p.size+7)
        self.pos = p.positions(self.x, {})
        self.ctrl = p.decorate(self.b, self.x, self.pos)
        self.tokens, self.sites, self.dirty = set(), set(), set()
        self.fixed = {3: set(), 5: set()}
        self.root = 0, 0, 0
        blank = dict.fromkeys(p.edges, 0)
        self.flow = {q: fit(p, q, self.ctrl, set(), blank, self.root) for q in (3, 5)}
        self.transcript = []

    def check(self, ctrl, flow):
        p = self.p
        word = p.full(ctrl, flow)
        for values in self.transcript:
            assert values.items() <= word.items()
        missed = Counter(p.where[i] for i, row in enumerate(p.rows) if not holds(row, word))
        total = sum(ctrl[j] for j in p.source)
        assert missed == Counter((q, self.root) for q in (3, 5) if total % q)
        return word

    def reply(self, row):
        """Observe a whole clause. The call receives just this next index."""
        p = self.p
        assert len(self.transcript) < p.t
        owner = p.where[row]
        if owner:
            q, v = owner
            self.dirty.add(v[0])
            assert len(self.dirty) < p.h
            if self.root[0] in self.dirty:
                self.root = min(set(range(p.h))-self.dirty), 0, 0
                self.flow = {a: fit(p, a, self.ctrl, self.fixed[a], f, self.root)
                             for a, f in self.flow.items()}
            self.fixed[q].add(v)
            self.sites.update(i-6 for i, e in p.source.items()
                              if 6 <= i < p.last and e[0][0] in self.dirty)
        else:
            tokens, sites = p.reservation(map(abs, p.rows[row]), self.pos)
            self.tokens.update(tokens)
            self.sites.update(sites)
        word = self.check(self.ctrl, self.flow)
        assert holds(p.rows[row], word)
        response = {abs(i): word[abs(i)] for i in p.rows[row]}
        self.transcript.append(response)
        assert len(self.sites) <= 4*len(self.transcript)
        return response

    def finish(self, prime):
        """Freeze the transcript, choose one balanced and one moving sector."""
        p = self.p
        weight = p.size+prime-1
        assert len(self.sites) <= p.size
        x = [self.x[i] if i in self.sites else 0 for i in range(p.nsites)]
        loose = sorted(set(range(p.nsites))-self.sites, reverse=True)
        for i in loose[:weight-sum(x)]:
            x[i] = 1
        assert sum(x) == weight
        pos = p.positions(x, {token: self.pos[token] for token in self.tokens})
        ctrl = p.decorate(self.b, x, pos)
        flow = {q: fit(p, q, ctrl, self.fixed[q], f, self.root)
                for q, f in self.flow.items()}
        assert (1+weight) % prime == 0 and (1+weight) % (8-prime) != 0
        return self.check(ctrl, flow)
