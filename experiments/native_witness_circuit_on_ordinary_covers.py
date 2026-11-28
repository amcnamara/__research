"""Sheet-identical circuit instructions on the literal double-cover printer."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction as F

from check_sat_loss_at_five_row_junctions import print_native


@dataclass(frozen=True)
class CopyGate:
    address: tuple
    row: tuple
    control: int
    target: int
    offset: int = 0


def routing_tree(base, omitted, root):
    """Each clause is represented by a path of its three retained vertices."""
    n = max(abs(v) for row in base for v in row)
    graph = [[] for _ in range(n+3*len(base)+1)]
    for f, row in enumerate(base):
        ports = [n+3*f+i+1 for i in range(3)]
        pairs = list(zip(map(abs, row), ports)) + list(zip(ports, ports[1:]))
        for kind, (left, right) in enumerate(pairs):
            if kind == 2 and f in omitted:
                continue
            offset = int(kind == 1) * (1 ^ (row[0] < 0) ^ (row[1] < 0))
            graph[left].append((right, f, kind, True, offset))
            graph[right].append((left, f, kind, False, offset))
    levels = []
    depth = {root: 0}
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v, f, kind, forward, offset in graph[u]:
            if v in depth:
                continue
            d = depth[u]
            if len(levels) == d:
                levels.append([[] for _ in range(5)])
            levels[d][kind].append((f, kind, forward, offset))
            depth[v] = d+1
            queue.append(v)
    if len(depth) != len(graph)-1:
        raise ValueError("the supplied deleted ports must leave a connected base")
    return levels


def copy_instructions(batch):
    """Two selected literal phase layers implement the specified signed CNOT fanout."""
    if not batch:
        return []
    targets = {g.target for g in batch}
    controls = {g.control for g in batch}
    spectators, correction = set(), set()
    if len(targets) != len(batch) or targets & controls:
        raise ValueError("each target must be fresh within the batch")
    for g in batch:
        endpoint = {g.control, g.target}
        remaining = set(map(abs, g.row))-endpoint
        if len(remaining) != 1:
            raise ValueError("the selected literal row must contain both endpoints")
        spectators.update(remaining)
        # A positive literal is false at zero, introducing Z on the other endpoint.
        for a, b in ((g.control, g.target), (g.target, g.control)):
            if a in g.row:
                correction.symmetric_difference_update({b})
    if spectators & (controls | targets):
        raise ValueError("a toggled spectator is also a live endpoint")
    addresses = tuple(g.address for g in batch)
    return [('H', targets), ('phase', (F(1), addresses)), ('X', spectators),
            ('phase', (F(1), addresses)), ('X', spectators), ('Z', correction),
            ('H', targets), ('X', {g.target for g in batch if g.offset})]


class NativeWitnessCircuit:
    """Construct on the published base and actual signed lift, without lifted sheet names."""

    def __init__(self, base, rows, walks, decorated, *, store_in_helper=False):
        if len(rows) != 2*len(base):
            raise ValueError("expected a double cover with the clause projection")
        self.rows = rows
        self.decorated = decorated
        self.anchor, self.last, self.blocks = print_native(rows, decorated)
        self.stride = 3+int(decorated)
        self.width = 10+3*int(decorated)
        self.row_stride = 5+2*int(decorated)
        self.root_clause = 0
        root = abs(base[self.root_clause][0])
        self.roots = {abs(rows[2*self.root_clause+j][0]) for j in (0, 1)}
        if len(self.roots) != 2:
            raise ValueError("the root port must be a bijection")
        omitted = {walk[0][0] for walk in walks}
        levels = routing_tree(base, omitted, root)
        self.height = len(levels)
        self.forward = []
        for level in levels:
            for local in level:
                if local:
                    self.forward.append([self.edge(2*f+j, kind, direction, offset)
                                         for f, kind, direction, offset in local for j in (0, 1)])

        stores = {}
        for f, row in enumerate(base):
            for i, v in enumerate(row):
                if abs(v) != root:
                    stores.setdefault(abs(v), (f, i))
        self.save = []
        for f, i in stores.values():
            for j in (0, 1):
                raw = 2*f+j
                pos = self.row_stride*i+4
                store = self.vertex(raw, i)+(2 if store_in_helper else 1)
                self.save.append(CopyGate((raw, pos), self.blocks[raw][pos],
                                          abs(rows[raw][i]), store))
        self.restore = [CopyGate(g.address, g.row, g.target, g.control) for g in self.save]
        self.finish = [self.edge(f, 0, True, int(row[0] < 0)) for f, row in enumerate(rows)]

    def vertex(self, f, i):
        return self.anchor + self.width*f + self.stride*i + 1

    def edge(self, f, kind, forward, offset):
        if kind < 3:
            i = kind
            left, right = abs(self.rows[f][i]), self.vertex(f, i)
            pos = self.row_stride*i
        else:
            i = kind-2
            left, right = self.vertex(f, i-1), self.vertex(f, i)
            pos = self.row_stride*i+2
        u, v = (left, right) if forward else (right, left)
        return CopyGate((f, pos), self.blocks[f][pos], u, v, offset)

    def initial_pins(self):
        # Only the two root-clause blocks receive the initial parity phase.
        pins = set()
        for j in (0, 1):
            f = 2*self.root_clause+j
            for i in range(3):
                v = self.vertex(f, i)
                pins.update((v+1, v+2))
                if self.decorated:
                    pins.add(v+3)
        return pins

    def final_pins(self):
        pins = set()
        for f in range(len(self.rows)):
            for i in range(3):
                v = self.vertex(f, i)
                pins.update((v+1, v+2))
                if i:
                    pins.add(v)
                if self.decorated and i == 0:
                    pins.add(v+3)
        return pins

    def copy_batches(self):
        return self.forward + [self.save] + self.forward[::-1] + [self.restore, self.save, self.finish]

    def instructions(self):
        """Local gates and original row addresses. Angles are in units of pi."""
        # exp(+i pi X_a/4) and exp(-i pi X_root/8) on the two symmetric roots.
        selected = tuple((2*self.root_clause+j, k) for j in (0, 1)
                         for k in range(len(self.blocks[2*self.root_clause+j])))
        start = self.initial_pins()
        yield from [('X', start), ('H', self.roots | {self.anchor}),
                    ('phase', (F(1), selected)), ('exp_iX', (F(1, 4), {self.anchor})),
                    ('phase', (F(1), selected)), ('exp_iX', (F(-1, 8), self.roots)),
                    ('H', {self.anchor}), ('X', start)]
        for batch in self.copy_batches():
            yield from copy_instructions(batch)
        yield 'X', self.final_pins()
