"""Weighted plane cubic T-joins and the two-chart proposal on the physical XOR path."""

from collections import defaultdict
from fractions import Fraction as F
from math import isqrt, lcm, prod
from random import SystemRandom

from affine_physical_xor_path import AffineParityPath
from passive_packet_perfect_sample import coin
from spanning_tree_clause_selection import determinant
from xor_output_parity_path import from_parity_clauses


def endpoints(rotations):
    ends = {}
    for v, row in enumerate(rotations):
        for edge in row:
            ends.setdefault(edge, []).append(v)
    if set(ends) != set(range(len(ends))) or any(len(pair) != 2 for pair in ends.values()):
        raise ValueError("each consecutive edge ID must have two incidences")
    return [tuple(ends[e]) for e in range(len(ends))]


def tree_join(rotations, edges, odd):
    if not odd <= set(range(len(rotations))) or len(odd) % 2:
        raise ValueError("the odd-vertex set must have even cardinality and use graph vertices")
    parent = {0: None}
    order = [0]
    for v in order:
        for e in rotations[v]:
            a, b = edges[e]
            w = a + b - v
            if w not in parent:
                parent[w] = (v, e)
                order.append(w)
    if len(parent) != len(rotations):
        raise ValueError("the supplied cubic graph must be connected")
    due = set(odd)
    join = set()
    for v in reversed(order[1:]):
        if v in due:
            w, e = parent[v]
            join.add(e)
            due.symmetric_difference_update((w,))
    return frozenset(join)


def orient_surface(rotations, edges, genus):
    """Orient all facial walks except the root face oddly in their traversal direction."""
    following = [{e: row[(i+1) % len(row)] for i, e in enumerate(row)} for row in rotations]
    face = {}
    walks = []
    for start, row in enumerate(rotations):
        for first in row:
            if (start, first) in face:
                continue
            v, e = start, first
            walk = []
            while (v, e) not in face:
                face[v, e] = len(walks)
                walk.append((v, e))
                a, b = edges[e]
                v = a + b - v
                e = following[v][e]
            walks.append(walk)
    if len(rotations) - len(edges) + len(walks) != 2-2*genus:
        raise ValueError("the rotation system has the wrong Euler characteristic")
    dual = [[] for _ in walks]
    for e, (a, b) in enumerate(edges):
        left, right = face[a, e], face[b, e]
        if left != right:
            dual[left].append((right, e))
            dual[right].append((left, e))
    order = [0]
    parent_edge = {0: None}
    for side in order:
        for other, e in dual[side]:
            if other not in parent_edge:
                parent_edge[other] = e
                order.append(other)
    if len(order) != len(walks):
        raise ValueError("the cellular rotation system must be connected")
    tails = [a for a, _ in edges]
    for side in reversed(order[1:]):
        if sum(tails[e] == v for v, e in walks[side]) % 2 == 0:
            e = parent_edge[side]
            tails[e] = sum(edges[e]) - tails[e]
    return tails, walks


def orient_plane(rotations, edges):
    return orient_surface(rotations, edges, 0)


def triangle_decoration(rotations, edge_count):
    """Replace each cyclically ordered cubic junction by three matching ports."""
    port_count = 3*len(rotations)
    ports = [[] for _ in range(edge_count)]
    edges = []
    cyclic = []
    for v, row in enumerate(rotations):
        for j, e in enumerate(row):
            port = 3*v+j
            ports[e].append(port)
            edges.append((port, 3*v+(j+1) % 3))
            cyclic.append((port_count+e, port, 3*v+(j-1) % 3))
    ports = tuple(map(tuple, ports))
    return ports, edges+list(ports), cyclic


class PlaneJoins:
    """Rotations give the cyclic edge IDs at each vertex."""

    def __init__(self, rotations, odd):
        if not rotations or any(len(row) != 3 for row in rotations):
            raise ValueError("every junction needs three incidences")
        self.rotations = tuple(map(tuple, rotations))
        self.graph_edges = endpoints(rotations)
        self.anchor = tree_join(rotations, self.graph_edges, set(odd))
        self.port_count = 3*len(rotations)
        self.ports, self.edges, self.cyclic = triangle_decoration(rotations, len(self.graph_edges))
        self.tails, self.faces = orient_plane(self.cyclic, self.edges)

    def mass(self, fields, pins=None):
        """Sum the product of the chosen entries, with any subset of edges clamped."""
        if len(fields) != len(self.ports) or any(len(pair) != 2 or min(pair) < 0 for pair in fields):
            raise ValueError("each edge needs two nonnegative weights")
        pins = dict(pins or {})
        if any(e not in range(len(fields)) or b not in (0, 1) for e, b in pins.items()):
            raise ValueError("invalid edge pin")
        for e, pair in enumerate(fields):
            if not all(pair):
                forced = int(bool(pair[1]))
                if not pair[forced] or pins.get(e, forced) != forced:
                    return F(0)
                pins[e] = forced
        fields = [(a or 1, b or 1) for a, b in fields]
        reference = [pair[int(e not in self.anchor)] for e, pair in enumerate(fields)]
        weights = [F(1)]*self.port_count
        for e, pair in enumerate(fields):
            weights.append(F(pair[int(e in self.anchor)], reference[e]))
        for e, bit in pins.items():
            if bit != int(e in self.anchor):
                weights[self.port_count+e] = 0
            else:
                for port in self.ports[e]:
                    for internal in self.cyclic[port][1:]:
                        weights[internal] = 0
        scale = lcm(*(w.denominator for w in weights))
        matrix = [[0]*self.port_count for _ in range(self.port_count)]
        for e, ((a, b), w) in enumerate(zip(self.edges, weights)):
            signed = int(w*scale) * (1 if self.tails[e] == a else -1)
            matrix[a][b] += signed
            matrix[b][a] -= signed
        square = determinant(matrix)
        value = isqrt(square)
        if value*value != square:
            raise ArithmeticError("the skew determinant must be a square")
        return F(value, scale**(self.port_count//2))*prod(reference)

    def draw(self, fields, rng=None):
        rng = SystemRandom() if rng is None else rng
        remaining = self.mass(fields)
        if not remaining:
            raise ValueError("the weighted T-join support is empty")
        pins = {}
        for e in range(len(fields)):
            with_one = self.mass(fields, pins | {e: 1})
            bit = int(coin(with_one/remaining, rng))
            pins[e] = bit
            remaining = with_one if bit else remaining-with_one
        return tuple(pins.values())


class PhysicalJoinProposal:
    """Sample an unsigned homogeneous join chart and use the full fixed-syndrome conditional."""

    def __init__(self, local, rotations, odd, pairs):
        self.local = local
        self.joins = PlaneJoins(rotations, odd)
        self.pairs = tuple(map(tuple, pairs))
        self.system = AffineParityPath(local, [])
        st = local.stage
        width = len(st.edge_groups)
        if (len(self.pairs) != len(self.joins.graph_edges) or any(len(p) != 2 for p in self.pairs)
                or sorted(i for p in self.pairs for i in p) != list(range(width))
                or any(not (set(st.scopes[i]) & set(st.scopes[j])) for i, j in self.pairs)):
            raise ValueError("matched pairs must partition the path into adjacent edges")
        if any(z is not None for z in st.targets[:width]):
            raise ValueError("the two rounds start with unobserved path parities")
        self.phase_fields = []
        self.phase_masses = []
        for b in (0, 1):
            lam = st.base.penalty
            p = 2*lam/(1+lam)**2 if b else lam/(1+lam)
            fields = []
            for groups in st.edge_groups:
                sign = b * (sum(st.base.groups[g].table[0] for g in groups) % 2)
                bias = (-1)**sign*(1-2*p)**len(groups)
                fields.append(((1+bias)/2, (1-bias)/2))
            paired = self.paired_fields(fields)
            self.phase_fields.append(paired)
            self.phase_masses.append(st.reference(b)*self.joins.mass(paired))

    def paired_fields(self, fields):
        return [(fields[i][0]*fields[j][0], fields[i][1]*fields[j][1]) for i, j in self.pairs]

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        phase = int(coin(self.phase_masses[1]/sum(self.phase_masses), rng))
        join = self.joins.draw(self.phase_fields[phase], rng)
        word = sum(bit << i for pair, bit in zip(self.pairs, join) for i in pair)
        fixed = self.system.stage_at((1 << (2*len(self.pairs)))-1, word)
        return self.local.body.named_draw(*fixed.prepare_full_sampler()(rng))


def from_planar_clauses(clauses, spacer, demand_after, rotations, odd, named_pairs, demand_step=None):
    local = from_parity_clauses(clauses, spacer, demand_after, {}, demand_step=demand_step)
    names = local.body.parent_ids
    index = {frozenset(names[p] for p in local.stage.scopes[i]): i
             for i in range(len(local.stage.edge_groups))}
    pairs = [(index[frozenset(e)], index[frozenset(f)]) for e, f in named_pairs]
    return PhysicalJoinProposal(local, rotations, odd, pairs)


def buffered_repetitions(groups, letters, marked):
    """Reorder actual repetitions and equality letters. Return their indices and the demand spacer."""
    buffers, probes, work = [], [], defaultdict(list)
    for i, (g, slot) in enumerate(letters):
        kind = groups[g].kind
        if kind == "equality":
            buffers.append(i)
        elif kind == "probe":
            probes.append(i)
        else:
            work[g, slot].append(i)
    if len(probes) != 1 or len(buffers) < sum(map(len, work.values()))+2:
        raise ValueError("the layout needs one probe and a true buffer for each work repetition")
    ordered = []
    for (g, _), indices in sorted(work.items()):
        pairs = [(index, buffers.pop()) for index in indices]
        if g in marked:
            if groups[g].kind != "copy" or len(pairs) < 2:
                raise ValueError("a marked copy needs at least two repeats per control")
            (c, a), (d, b) = pairs[:2]
            ordered.extend((c, d, a, b))
            pairs = pairs[2:]
        for pair in pairs:
            ordered.extend(pair)
    ordered.extend(buffers[:-1])
    demand = len(ordered)
    ordered.extend((probes[0], buffers[-1]))
    return ordered, demand


def locality_error(repetitions, coupling, spacer):
    """Uniform absolute log-odds error before the canonical majority test, on eight path edges."""
    exponent = (2*coupling)//5 - 5
    if exponent < 1:
        raise ValueError("the supplied coupling must establish a minority penalty")
    selector = F(1, 2**(96*exponent))
    theta = F(3, 1024**(spacer+1)-1)
    a = repetitions
    zeta = 1204*selector + (8072*a+max(2016*a, (32*coupling+1010)*a+2))*theta
    zone = 960*selector + 8064*a*theta
    return theta, zeta, 960*selector + 12*zeta*zone
