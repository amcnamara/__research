"""Recover an ordered old formula by short walks on a physically routed reference."""

from collections import defaultdict, deque
from functools import cache
from itertools import combinations, product
from math import isqrt

from individualizing_prime_side_reference_hubs import received_reference
from ordered_old_formula_from_reference_charts import OrderedOldFormula, numbered_reference
from recover_old_clauses_from_robust_reprints import decode_scopes, recover_parity_scopes


# Physical port number j denotes coordinate j%6 on shore j//6.
PALETTE = (0, 3, 4, 5, 6, 7, 8, 11, 13)


def nine_port_links(side):
    """Use the Misra–Gries fan algorithm on the loop-free, simple reference graph."""
    graph = numbered_reference(side)
    incident = [{} for _ in graph]
    edges = sorted((u, v) for u in graph for v in graph[u] if u < v)
    for x, y in edges:
        fan = [y]
        while True:
            v = next((v for c, v in sorted(incident[x].items())
                      if v not in fan and c not in incident[fan[-1]]), None)
            if v is None:
                break
            fan.append(v)
        c = next(c for c in PALETTE if c not in incident[x])
        d = next(d for d in PALETTE if d not in incident[fan[-1]])
        path = []
        v, old, new = x, d, c
        while old in incident[v]:
            w = incident[v][old]
            path.append((v, w, old, new))
            v, old, new = w, new, old
        for a, b, old, _ in path:
            del incident[a][old], incident[b][old]
        for a, b, _, new in path:
            incident[a][new], incident[b][new] = b, a
        colors = {v:c for c, v in incident[x].items()}
        end = next(i for i, v in enumerate(fan) if d not in incident[v])
        for i in range(end):
            v, w = fan[i:i+2]
            color = colors[w]
            if color in incident[v]:
                raise ValueError("invalid fan rotation")
            del incident[w][color]
            incident[x][color], incident[v][color] = v, x
        incident[x][d], incident[fan[end]][d] = fan[end], x
    for a, by_color in enumerate(incident):
        for color, b in sorted(by_color.items()):
            if a < b:
                yield a, b, color


def affine_action(swap, a, b, point):
    shore, x = divmod(point, 13)
    return 13*(2-shore if swap else shore) + (a*x+b) % 13


ACTIONS = tuple(tuple(affine_action(swap, a, b, p) for p in range(39))
                for swap, a, b in product(range(2), range(1, 13), range(13)))


@cache
def ordered_seams(points, anchor):
    """Order marked seams in the lexicographically least local frame when each is rigid."""
    best, ordered = None, None
    for action in ACTIONS:
        addresses = tuple(action[p] for p in points)
        key = (action[anchor] if anchor is not None else -1, tuple(sorted(addresses)))
        if best is None or key < best:
            best, ordered = key, addresses
        elif key == best and addresses != ordered:
            ordered = None
    if ordered is None:
        return None
    return tuple(p for _, p in sorted(zip(ordered, points)))


def hub_coordinates(triples):
    """Recover one affine coordinate frame on the 39 unlabeled fibers of a clean hub."""
    adj = defaultdict(set)
    for triple in triples:
        for a, b in combinations(triple, 2):
            adj[a].add(b)
            adj[b].add(a)
    if len(triples) != 156 or len(adj) != 39:
        raise ValueError("incomplete clean hub")
    unused = set(adj)
    shores = []
    while unused:
        u = min(unused)
        part = {u} | {v for v in unused-adj[u] if len(adj[u] & adj[v]) == 22}
        if len(part) != 13:
            raise ValueError("invalid clean hub shore")
        unused -= part
        shores.append(part)
    shore_of = {v:j for j, group in enumerate(shores) for v in group}
    coord = {v:v if v in shores[0] else next(iter(shores[0]-adj[v])) for v in adj}
    rows = {tuple(coord[v] for v in sorted(triple, key=shore_of.__getitem__)) for triple in triples}
    for mid in range(3):
        low, high = [i for i in range(3) if i != mid]
        aligned = {(r[low], r[mid], r[high]) for r in rows}
        if all((z, y, x) in aligned for x, y, z in aligned):
            break
    else:
        raise ValueError("the clean triples have no middle shore")
    reflection = {(y, x):z for x, y, z in aligned}
    reflection.update({(v, v):v for v in shores[0]})
    zero, one = sorted(shores[0])[:2]
    labels = {}
    v = zero
    for j in range(13):
        labels[v] = 2*j % 13
        v = reflection[one, reflection[zero, v]]
    if len(labels) != 13 or any((labels[x]+labels[z]-2*labels[y]) % 13 for x, y, z in aligned):
        raise ValueError("the proposed numerical hub coordinates fail a clean triple")
    rank = {low:0, mid:1, high:2}
    return {v:13*rank[shore_of[v]]+labels[coord[v]] for v in adj}


def reference_orders(geo, scopes, hubs):
    near = geo.clean_neighbors
    fiber_at = {}
    owners = defaultdict(set)
    ports, anchors = {}, {}
    for hub, sites in hubs.items():
        twins = defaultdict(list)
        for v in sites:
            twins[frozenset(near[v] & sites)].append(v)
        ports[hub] = []
        anchors[hub] = None
        for pair in twins.values():
            if len(pair) != 2:
                raise ValueError("a reference fiber has two raw sites")
            f = min(pair)
            owners[f].add(hub)
            for raw in pair:
                fiber_at[raw] = f
            if len(near[f]) == 64:
                anchors[hub] = f
            elif len(near[f]) == 96:
                ports[hub].append(f)
    triples = defaultdict(set)
    for a, b, c in scopes:
        if a in fiber_at and b in fiber_at and c in fiber_at:
            x, y, z = fiber_at[a], fiber_at[b], fiber_at[c]
            for hub in owners[x] & owners[y] & owners[z]:
                triples[hub].add(tuple(sorted((x, y, z))))
    orders = {}
    for hub, seams in ports.items():
        coordinates = hub_coordinates(triples[hub])
        neighbor = {}
        for f in seams:
            other, = owners[f] - {hub}
            neighbor[coordinates[f]] = other
        anchor = anchors[hub]
        order = ordered_seams(tuple(sorted(neighbor)), coordinates.get(anchor))
        if order is None:
            if len(hubs) < 81:
                return None
            raise ValueError("the received reference has a locally ambiguous seam")
        orders[hub] = tuple(neighbor[p] for p in order)
    return orders


def short_word_order(orders, root):
    """Breadth-first search implements least length, then lexicographically least port word."""
    seen = {root}
    pending = deque([root])
    chart = {}
    while pending:
        v = pending.popleft()
        chart[len(chart)] = v
        for w in orders[v]:
            if w not in seen:
                seen.add(w)
                pending.append(w)
    if len(chart) != len(orders):
        raise ValueError("disconnected reference")
    return chart


class ShortWordOldFormula(OrderedOldFormula):
    def __init__(self, geometry, scopes):
        reference = received_reference(geometry)
        super().__init__(geometry, reference=reference)
        self.orders = reference_orders(geometry, scopes, reference[1])

    def presentations(self):
        roots = [v for v in self.graph if len(self.graph[v]) == 4]
        if self.orders is None or (not roots and isqrt(len(self.graph)) < 9):
            yield from super().presentations()
            return
        if not 1 <= len(roots) <= 9:
            raise ValueError("the reference has an unexpected number of degree-four roots")
        for root in roots:
            yield self.presentation(short_word_order(self.orders, root))

    @classmethod
    def from_print(cls, clauses):
        scopes, n, size = recover_parity_scopes(clauses)
        _, geo = decode_scopes(scopes, n, size, retain_geometry=True)
        return cls(geo, scopes)
