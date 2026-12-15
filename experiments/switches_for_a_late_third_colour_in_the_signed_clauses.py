"""A two-colour circulation and a late demand on the recovered wheel network.

read receives ordinary signed clauses and a list of signed literals. On the
recognized class the two-colour case is polynomial. An optional search on
two exceptional arcs is a diagnostic with an explicit node budget.
False is a certificate of impossibility. None is a decline.
"""
from collections import Counter, defaultdict, deque
from itertools import product

import networkx as nx

import finding_a_cover_by_one_ternary_equation_per_square as sq
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions

# Arrival ports at the five cells and the two external output indices.
# Internal wires are named by the transmitting port. External inputs 10,11.
WHEEL = (4, 11, 6, 1, 7, 3, 10, 9, 0, 2, 5, 8)
OFF = (0, 1, 0, 2)


def cell(x, y, z, t):
    return (x+y-z-t) % 3 == 0 and (x == y or z == t)


def positive_table(ports):
    """Return all terminal lifts of one small patch. No global pin used."""
    if any(len(set(P)) != 4 for P in ports):
        raise ValueError("use Patch for a self loop")
    occ = Counter(e for P in ports for e in P)
    ends = [sorted(e for P in ports for e in P[j:j+2] if occ[e] == 1) for j in (0, 2)]
    rim = tuple(ends[0]+ends[1])
    if len(rim) != 4 or len(ends[0]) != 2:
        return None
    states = [r for r in product(range(3), repeat=4) if cell(*r)]
    ans = {}
    # The ordering is only a speed aid. All 15 states at each cell are tested.
    def visit(left, have):
        if not left:
            ans.setdefault(tuple(have[e] for e in rim), have)
            return
        j = max(left, key=lambda v: sum(e in have for e in ports[v]))
        P = ports[j]
        for r in states:
            if all(have.get(e, a) == a for e, a in zip(P, r)):
                visit(left-{j}, have | dict(zip(P, r)))
    visit(set(range(len(ports))), {})
    return rim, ans


def rim_ports(a):
    return [(*a[2*i:2*i+2], 2*i, 2*i+1) for i in range(len(a)//2-1)]


SWITCH = {p for p in product(range(3), repeat=4) if sorted(p[:2]) == sorted(p[2:])}


def recover(E, data):
    """Normalize the ports and find the disjoint wheels from incidences."""
    rows = list(sq.port_rows(E, data))
    adj = defaultdict(list)
    for v, (_, P, _) in enumerate(data):
        if len(set(P)) != 4:
            return None
        for j, e in enumerate(P):
            adj[e].append((v, tuple((sq.value(rows[v][j], sq.plus(sq.L(0), sq.L(e+1, x)))
                                      - OFF[j]) % 3 for x in range(3))))
    # Basing any one square by an affine map bases the whole connected chart.
    # Normalize all port values to that frame. Decline nontrivial holonomy.
    gauge = {0: (0, 1, 2)}
    link = {}
    q = deque([0])
    N = [set() for _ in data]
    while q:
        v = q.popleft()
        for e in data[v][1]:
            left, right = adj[e]
            if left[0] != v:
                left, right = right, left
            w, h = right
            if v == w:
                return None
            N[v].add(w)
            link[e] = sq.compose(gauge[v], left[1])
            g = sq.compose(link[e], sq.inv(h))
            if w in gauge:
                if gauge[w] != g:
                    return None
            else:
                gauge[w] = g
                q.append(w)
    if any(len(s) != 4 for s in N):
        return None
    # A rim cell has an outside neighbour isolated in its neighbourhood.
    centers = [v for v, s in enumerate(N) if all(len(N[j] & s) == 2 for j in s)]
    groups = [N[v] | {v} for v in centers]
    if 5*len(groups) != len(data) or len(set().union(*groups)) != len(data):
        return None
    tables = []
    for G in groups:
        # A fixed five-vertex table checks both orientations of the drawing.
        entry = positive_table([data[j][1] for j in sorted(G)])
        if entry is None or set(entry[1]) != SWITCH:
            return None
        tables.append(entry)
    head = {e: i for i, (r, _) in enumerate(tables) for e in r[:2]}
    tail = {e: i for i, (r, _) in enumerate(tables) for e in r[2:]}
    if tail.keys() != head.keys() or len(head) != 2*len(tables):
        return None
    return {e: (tail[e], head[e]) for e in head}, tables, link, rows


def two_colours(edges, pins):
    """Use colour a on a unit-capacity circulation, b on its complement."""
    colours = sorted(set(pins.values()))
    if len(colours) <= 1:
        return dict.fromkeys(edges, next(iter(colours), 0))
    a, b = colours
    balance = Counter()
    G = nx.DiGraph()
    for e, (u, v) in edges.items():
        if e in pins:
            if pins[e] == a:
                balance[u] -= 1
                balance[v] += 1
        else:
            # Preserve indexed arcs via private subdivision nodes.
            G.add_edge(u, ('e', e), capacity=1)
            G.add_edge(('e', e), v, capacity=1)
    G.add_nodes_from(['s', 't'])
    for u, d in balance.items():
        if d > 0:
            G.add_edge('s', u, capacity=d)
        elif d < 0:
            G.add_edge(u, 't', capacity=-d)
    size, flow = nx.maximum_flow(G, 's', 't',
                                 flow_func=nx.algorithms.flow.edmonds_karp)
    if size != sum(d for d in balance.values() if d > 0):
        return False
    return {e: pins[e] if e in pins else (a if flow[u]['e', e] else b)
            for e, (u, v) in edges.items()}


def path(out, s, t, blocked):
    pred = {s: None}
    q = deque([s])
    while q:
        v = q.popleft()
        if v == t:
            route = []
            while v != s:
                e, v = pred[v]
                route.append(e)
            return route[::-1]
        for e, w in out[v]:
            if w not in pred and e not in blocked:
                pred[w] = (e, v)
                q.append(w)
    return None


def two_returns(edges, pins, budget, log):
    """Diagnostic only. Enumerate simple paths for the first return."""
    (z, _), (a, m), (b, n) = Counter(pins.values()).most_common()
    if m != 1 or n != 1:
        return None
    A, B = (next(e for e in pins if pins[e] == i) for i in (a, b))
    target, start = edges[A]
    t, s = edges[B]
    free = defaultdict(list)
    for e, (u, v) in edges.items():
        if e not in pins:
            free[u].append((e, v))
    stack = [(start, {start}, set())]
    count = 0
    while stack and count < budget:
        count += 1
        u, used, W = stack.pop()
        P = path(free, s, t, W)
        if P is None:
            continue
        if u == target:
            log.append(('two paths', count, len(W), len(P)))
            return {e: a if e in W or e == A else b if e in P or e == B else z
                    for e in edges}
        for e, v in free[u]:
            if v not in used:
                stack.append((v, used | {v}, W | {e}))
    log.append(('paths left', count, len(stack)))
    return None if stack else False


class Network:
    def __init__(self, C):
        self.C = C
        self.model = m = sq.RainbowSource(C)
        self.rare = {s.sites[b.bit_length()-1] * (-1 if msk & b else 1): i
                     for i, (s, (b, msk)) in enumerate(zip(m.source.cores, m.local))}
        chart = sq.identify(m.triples, parallel=True)
        if chart is None:
            raise ValueError("no incidence chart")
        sides, E = chart
        for cells in partitions(sides, E):
            k, data = frames(E, cells)
            if k and (dec := recover(E, data)) is not None:
                self.edges, self.tables, self.link, self.rows = dec
                self.E, self.data = E, data
                self.lookup = {i: (e, self.link[e][x]) for e in self.edges
                               for (x, _), i in E[e][2].items()}
                return
        raise ValueError("no wheel chart")

    def solve(self, literals, log=None, *, budget=0):
        literals = tuple(literals)
        if log is None:
            log = []
        pins = {}
        for literal in literals:
            pair = self.lookup.get(self.rare.get(literal))
            if pair is None:
                return None
            e, x = pair
            if e in pins and pins[e] != x:
                return False
            pins[e] = x
        log.append(('switches', len(self.tables), sorted(Counter(pins.values()).values())))
        if len(set(pins.values())) < 3:
            D = two_colours(self.edges, pins)
        elif budget > 0:
            D = two_returns(self.edges, pins, budget, log)
        else:
            return None
        if not D:
            return D
        values = {}
        for rim, table in self.tables:
            lift = table[tuple(D[e] for e in rim)]
            assert all(values.get(e, x) == x for e, x in lift.items())
            values.update(lift)
        sol = sq.total(sq.L(0), *(sq.L(e+1, self.link[e].index(x)) for e, x in values.items()))
        J = sq.lift(self.E, self.data, self.rows, sol)
        assert all(self.rare[l] in J for l in literals)
        W = self.model.old_word(J, pay=False)
        assert all(W[abs(l)] == int(l > 0) for l in literals)
        assert all(any(W[abs(l)] == int(l > 0) for l in row) for row in self.C)
        return W


def read(C, literals, log=None, *, budget=0):
    try:
        model = Network(C)
    except ValueError:
        return None
    return model.solve(literals, log, budget=budget)
