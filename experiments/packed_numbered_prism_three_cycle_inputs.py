"""Packed emitter and reader for the one-repeat signed prism file at registered strength.

Use the standard templates, and index by physical names. No block starts, signs,
port permutations or vertex maps cross from the emitter into PackedReader.
"""

from collections import defaultdict
from itertools import permutations
from types import SimpleNamespace

import networkx as nx
import numpy as np

from check_sat_loss_at_five_row_junctions import print_native
from few_field_draws_from_numbered_ornamented_sat_stars import OrdinarySpinLaw, acquire_ornaments
from gaussian_witnesses_on_signed_ordinary_triples import _private_truths
from hot_rows_and_cold_hard_equations_on_the_genuine_sat_restriction import COLD_CELL
from included_rows_at_one_common_sat_temperature import grid_weight
from planar_independent_sets_in_named_buffered_sat_reference_words import triangle_rich_cubic


def template(decorated):
    anchor, last, (rows,) = print_native(((1, 2, 3),), decorated)
    return np.array(rows, dtype=np.int32), last-anchor


def emit(program, decorated, seed):
    """Return shuffled signed triples, frame, shuffled observed pairs, unobserved names."""
    rows,pins,series = emit_series((program,),decorated,seed)
    observations,tap = next(series)
    return rows,pins,observations,tap


def emit_series(programs, decorated, seed):
    """Encode many programs on one signed file, exposing only observations and taps."""
    programs = iter(programs)
    program = next(programs)
    job = program.prism()
    graph, _ = triangle_rich_cubic(job.prism)
    n = len(graph)
    pairs = [(x, y, 1) for x, y in graph.edges()]
    for v in range(n):
        p = n+3*v
        pairs.extend(((v, p, 0), (v, p, 0), (p+1, p, 0), (p+1, p+2, 1), (p+2, p, 0)))
    factors = np.asarray(pairs, dtype=np.int32)
    a, b, target = factors.T
    sites = 120*n
    count = len(factors)
    source = np.empty((count, 30, 3), dtype=np.int32)
    source[:, :, 0] = np.arange(sites+1, sites+count+1)[:, None]
    source[:, 15:, 0] *= -1
    for index, vertices in enumerate((a, b), 1):
        source[:, :, index] = 30*vertices[:, None] + np.arange(1, 31)
    source[:, 0, 1] *= 2*target-1
    source = source.reshape(-1, 3)
    form, stride = template(decorated)
    anchor = sites + count + 1
    total = anchor + stride*len(source)
    if total >= 2**31-1:
        raise ValueError("use larger addresses for this replay")
    rng = np.random.default_rng(seed)
    # A random signed permutation fixing only the prescribed low-name convention.
    names = np.arange(total+1, dtype=np.int32)
    centers = 1 + 30*(n+3*np.arange(n)+1)
    rng.shuffle(names[n+1:])
    names[1:n+1], names[centers] = names[centers].copy(), names[1:n+1].copy()
    names[1:] *= 1-2*rng.integers(0, 2, total, dtype=np.int8)
    bundles = names[1:sites+1].reshape(-1, 30)
    offsets = (bundles < 0).sum(axis=1)%2
    labels = np.sort(np.abs(bundles), axis=1)
    frame = rng.integers(0, 2, (3*n, 30), dtype=np.int8)
    frame[:, 0] ^= np.asarray((offsets[n:]+frame.sum(axis=1))%2, dtype=np.int8)
    pins = dict(zip(map(int, labels[n:].flat), map(int, frame.flat), strict=True))

    def measure(item):
        observations = []
        for u, v, z in item.checks:
            rhs = int(z ^ offsets[u] ^ offsets[v])
            observations.extend(((int(x), int(y)), rhs if i == 0 else 0)
                                for i, (x, y) in enumerate(zip(labels[u], labels[v], strict=True)))
        u, phase = item.probe
        observations.extend(((int(labels[u, j]), int(labels[u, j+1])),
                             int(phase ^ offsets[u]) if j == 0 else 0) for j in range(0, 28, 2))
        tap = tuple(map(int, labels[u, 28:]))
        rng.shuffle(observations)
        return tuple((pair[::-1] if rng.integers(2) else pair, z) for pair, z in observations),tap

    original = measure(job)

    def series():
        yield original
        for other in programs:
            if other.m != program.m:
                raise ValueError("program sizes must agree on a common signed file")
            yield measure(other.prism())

    # print_native on disjoint path-private names, with the original single anchor.
    result = np.empty((len(source)*len(form), 3), dtype=np.int32)
    perms = np.array(list(permutations(range(3))), dtype=np.int8)
    batch = 10000
    for first in range(0, len(source), batch):
        part = source[first:first+batch]
        block = np.empty((len(part), 5+stride), dtype=np.int32)
        block[:, 1:4] = part
        block[:, 4] = anchor
        block[:, 5:] = anchor+stride*np.arange(first, first+len(part))[:, None]+np.arange(1, stride+1)
        triples = (block[:, np.abs(form)] * np.sign(form)).reshape(-1, 3)
        triples = names[np.abs(triples)] * np.sign(triples)
        order = perms[rng.integers(0, 6, len(triples))]
        result[first*len(form):first*len(form)+len(triples)] = np.take_along_axis(triples, order, 1)
    # Shuffle opaque records instead of copying individual Python triples.
    rng.shuffle(result.view("V12").ravel())
    return result,pins,series()


def panels(rows, batch=262144):
    for i in range(0, len(rows), batch):
        yield rows[i:i+batch]


def signed_layers(rows, degree, anchor, decorated):
    """Recover the three wires leaving each anchor incidence and all their addresses."""
    # Identify helpers by degree one, their rights by degree three. Source degree >= 6.
    right = np.flatnonzero(degree == 3).astype(np.int32)
    wire_id = np.zeros(len(degree), dtype=np.int32)
    wire_id[right] = np.arange(1, len(right)+1)
    records = np.zeros((len(right)+1, 3), dtype=np.int32)
    ends = np.zeros((len(right)+1, 2), dtype=np.int32)
    for panel in panels(rows):
        d = degree[np.abs(panel)]
        for pick, helper in (((d == 1).any(axis=1), True),
                             ((d == 3).any(axis=1) & (d != 1).all(axis=1), False)):
            triples = panel[pick]
            order = np.argsort(d[pick], axis=1)
            a, b, c = np.take_along_axis(triples, order, 1).T
            if helper:
                records[wire_id[np.abs(b)]] = np.stack((c, b, a), axis=1)
            else:
                # Both signs of a wire describe the same unordered pair with the same sign step.
                ends[wire_id[np.abs(a)]] = np.stack((b, c), axis=1)
    if not records[1:].all() or not ends[1:].all():
        raise ValueError("incomplete wire table")
    v = np.abs(ends)
    incoming = np.zeros(len(degree), dtype=np.int32)
    ids = np.arange(len(ends), dtype=np.int32)
    for col in v.T:
        np.bitwise_xor.at(incoming, col, ids)
    current = np.flatnonzero((v == anchor).any(axis=1)).astype(np.int32)
    if len(current)*3 != len(right):
        raise ValueError("bad anchor degree")
    stride = 13 if decorated else 10
    source = np.empty((len(current), 3), dtype=np.int32)
    private = np.zeros((len(current), stride), dtype=np.int32)
    prev = np.full(len(current), anchor, dtype=np.int32)
    occ = np.zeros(len(degree), dtype=np.int32)
    for j in range(3):
        a, b = ends[current].T
        if not ((np.abs(a) == np.abs(prev)) | (np.abs(b) == np.abs(prev))).all():
            raise ValueError("broken signed path")
        nxt = (np.abs(a) ^ np.abs(b) ^ np.abs(prev)) * (-np.sign(a)*np.sign(b)*np.sign(prev))
        k = j*(3+int(decorated))
        occ[np.abs(nxt)] = np.arange(1, len(current)+1)
        source[:, j] = records[current, 0]
        private[:, k] = nxt
        private[:, k+1:k+3] = records[current, 1:]
        if j < 2:
            current = incoming[np.abs(nxt)] ^ current
            if not current.all():
                raise ValueError("truncated path")
        prev = nxt
    del incoming, records, ends, v, ids, wire_id
    dest = private[:, :stride-1:3+int(decorated)]
    # The pad sign is immaterial. For the decoration pair use the sign of the
    # arriving vertex and the received decoration literal in the same clause.
    signed_role = np.zeros(len(degree), dtype=np.int8)
    signed_role[anchor] = 1
    signed_role[np.abs(dest)] = np.sign(dest)*np.arange(2, 5, dtype=np.int8)
    for panel in panels(rows):
        d = degree[np.abs(panel)]
        pick = ((d == 2) | (d == 4)).any(axis=1)
        x, y, z = np.take_along_axis(panel[pick], np.argsort(d[pick], axis=1), 1).T
        closing = degree[np.abs(x)] == 4
        private[occ[np.abs(y[closing])]-1, -1] = np.abs(x[closing])
        if decorated:
            x, y, z = x[~closing], y[~closing], z[~closing]
            a, b = signed_role[np.abs(y)], signed_role[np.abs(z)]
            test = np.abs(a) > np.abs(b)
            q = np.where(test, y, z)
            role = np.where(test, a, b)
            private[occ[np.abs(q)]-1, (np.abs(role)-1)*4-1] = x*np.sign(q)*np.sign(role)
    if not private.all():
        raise ValueError("unresolved decoration or pad")
    return source, private


def verify(rows, anchor, source, private, decorated, total):
    """Match every observed signed triple to a unique template address, with no hash."""
    form, stride = template(decorated)
    if len(rows) != len(source)*len(form):
        raise ValueError("incorrect path inventory")
    address = np.zeros(total+1, dtype=np.int32)
    role = np.zeros(total+1, dtype=np.int8)
    address[np.abs(private)] = np.arange(1, len(source)+1)[:, None]
    role[np.abs(private)] = np.arange(5, 5+stride) * np.sign(private)
    role[anchor] = 4
    if (np.count_nonzero(address) != private.size or address[anchor] or role[np.abs(source)].any()
            or len(np.unique(np.abs(source)))+1+private.size != total):
        raise ValueError("overlapping or incomplete names")

    def keys(triples):
        x, y, z = (np.sort(triples, axis=1).astype(np.int32)+18).T
        return (x*37+y)*37+z

    # Each emitted row contains at most one source. Retain that signed name separately.
    pattern = np.where(np.abs(form) <= 3, form, 0)
    key = keys(np.where(pattern == 0, form, 0))
    if len(set(key)) != len(form):
        raise ArithmeticError("private roles fail to distinguish template rows")
    lookup = np.full(37**3, -1, dtype=np.int32)
    lookup[key] = np.arange(len(form))
    position = pattern.sum(axis=1)-1
    seen = np.zeros(len(rows), dtype=bool)
    for panel in panels(rows):
        names = np.abs(panel)
        ids = address[names]
        owner = ids.max(axis=1)
        if not owner.all() or ((ids != 0) & (ids != owner[:, None])).any():
            raise ValueError("crossed private paths")
        roles = role[names]*np.sign(panel)
        slot = lookup[keys(roles)]
        if (slot < 0).any():
            raise ValueError("wrong signed private roles")
        old = (panel*(roles == 0)).sum(axis=1)
        expected = np.where(position[slot] < 0, 0, source[owner-1, position[slot]])
        if (old != expected).any():
            raise ValueError("wrong signed external literal")
        seen[len(form)*(owner-1)+slot] = True
    if not seen.all():
        raise ValueError("repeated or missing native row")


def to_int(bits):
    return int.from_bytes(np.packbits(bits, bitorder="little").tobytes(), "little")


class PackedNative:
    """Exact parse of the original two numbered templates. Arrays are one based."""

    def __init__(self, rows):
        if rows.ndim != 2 or rows.shape[1] != 3 or rows.dtype != np.int32:
            raise ValueError("packed input needs three signed int32 names per row")
        self.printed = rows
        self.total = max(int(rows.max()), -int(rows.min()))
        if not 0 < self.total < min(2**31-1, 3*len(rows)):
            raise ValueError("use a dense permutation of physical names")
        degree = np.zeros(self.total+1, dtype=np.int32)
        for panel in panels(rows):
            np.add.at(degree, np.abs(panel).ravel(), 1)
        if degree[0] or not degree[1:].all():
            raise ValueError("missing or zero address")
        self.anchor = int(np.argmax(degree))
        self.decorated = bool((degree == 2).any())
        self.source, self.private = signed_layers(rows, degree, self.anchor, self.decorated)
        del degree
        verify(rows, self.anchor, self.source, self.private, self.decorated, self.total)
        self.order = np.argsort(np.abs(self.source[:, 0]), kind="stable")
        stars = self.source[self.order].reshape(-1, 30, 3)
        pivots = stars[:, :, 0]
        self.pivots = np.abs(pivots[:, 0])
        exterior = stars[:, :, 1:].reshape(-1, 60)
        if (len(np.unique(self.pivots)) != len(stars) or
                (np.abs(pivots) != self.pivots[:, None]).any() or
                ((pivots < 0).sum(axis=1) != 15).any() or
                np.isin(self.pivots, np.abs(exterior)).any()):
            raise ValueError("expected disjoint 15+15 pivots")
        self.sites = np.unique(np.abs(exterior)).tolist()
        self.mapping = range(self.total+1)
        self.targets = ((1+(exterior < 0).sum(axis=1))%2).tolist()
        self.ext = np.searchsorted(self.sites, np.abs(exterior)).astype(np.int32)
        if not (np.diff(np.sort(self.ext, axis=1), axis=1) > 0).all():
            raise ValueError("repeated star entry")

    def complete(self, w):
        """Optimize the pivot on each real star and restore its signed private paths."""
        if w < 0 or w.bit_length() > len(self.sites):
            raise ValueError("wrong exterior size")
        bits = np.zeros(self.total+1, dtype=np.uint8)
        packed = np.frombuffer(w.to_bytes((len(self.sites)+7)//8, "little"), dtype=np.uint8)
        bits[self.sites] = 1 ^ np.unpackbits(packed, bitorder="little")[:len(self.sites)]
        a = self.source[self.order].reshape(-1, 30, 3)
        false_tail = (bits[np.abs(a[:, :, 1:])] == (a[:, :, 1:] < 0)).all(axis=2)
        pos = (false_tail & (a[:, :, 0] > 0)).sum(axis=1)
        neg = false_tail.sum(axis=1)-pos
        bits[self.pivots] = pos > neg
        truth = (bits[np.abs(self.source)] ^ (self.source < 0)) @ np.array([1, 2, 4], dtype=np.uint8)
        loss = int(np.minimum(pos, neg).sum())
        lift = np.asarray(_private_truths(self.decorated), dtype=np.uint8)
        bits[np.abs(self.private)] = lift[truth] ^ (self.private < 0)
        literal = sum(int((bits[np.abs(c)] == (c < 0)).all(axis=1).sum()) for c in panels(self.printed))
        if literal != loss:
            raise ArithmeticError("private lift or signed literal loss changed")
        return loss, bits

    def prices(self, bits, repeat):
        """Return literal one-copy and registered costs for the copied completion."""
        bad = (bits[np.abs(self.source)] == (self.source < 0)).all(axis=1)
        loss = bad[self.order].reshape(-1, 30).sum(axis=1)
        variable = int(loss[self.variable].sum())
        fixed = int(loss.sum()) - variable
        return variable+fixed, variable*repeat+fixed


class PackedReader:
    """Recover the homogeneous spin reference without keeping dense mask tables."""

    def __init__(self, rows):
        native = self.native = PackedNative(rows)
        n, extra = divmod(len(native.sites), 120)
        if not n or extra:
            raise ValueError("incorrect exterior size")
        self.n = n
        by_id = native.ext.ravel()
        order = np.argsort(by_id, kind="stable")
        sizes = np.bincount(by_id)
        grouped = defaultdict(list)
        start = 0
        touched = set()
        for i, count in enumerate(sizes.tolist()):
            inc = tuple((order[start:start+count]//60).tolist())
            start += count
            grouped[inc].append(i)
            if i < n:
                if not touched.isdisjoint(inc):
                    raise ValueError("the greedy centers overlap")
                touched.update(inc)
        self.bundle_sites = tuple(tuple(block) for block in grouped.values())
        if len(grouped) != 4*n or any(len(s) != 30 for s in self.bundle_sites):
            raise ValueError("bad thirty-name incidence class")
        self.pinned = set()
        scopes = [[] for _ in native.targets]
        for i, inc in enumerate(grouped):
            if not touched.isdisjoint(inc):
                self.pinned.add(i)
            for j in inc:
                scopes[j].append(i)
        self.free = set(range(4*n))-self.pinned
        if len(self.free) != n or len(touched) != 2*n:
            raise ValueError("unexpected greedy pin set")
        network = nx.Graph()
        for (u, v), sign in zip(scopes, native.targets, strict=True):
            if network.has_edge(u, v):
                data = network[u][v]
                if data["sign"] != sign:
                    raise ValueError("contradictory star gauges")
                data["copies"] += 1
            else:
                network.add_edge(u, v, sign=sign, copies=1)
        native.variable = np.array([u in self.free or v in self.free for u, v in scopes])
        logical = network.subgraph(self.free)
        self.graph, self.nodes, self.ends = acquire_ornaments(logical)
        expected = {frozenset(e):(1, 1) for e in logical.edges()}
        self.attached = {}
        for v in self.nodes:
            p, = set(network[v])-self.free
            c, d = set(network[p])-{v}
            self.attached[v] = p
            for a, b, t, r in ((v,p,0,2), (p,c,0,1), (p,d,0,1), (c,d,1,1)):
                key = frozenset((a, b))
                if key in expected or not network.has_edge(a,b):
                    raise ValueError("invalid private attachment")
                expected[key] = t, r
        if len(expected) != network.number_of_edges():
            raise ValueError("extra attachment")
        self.phase = {self.nodes[0]:0}
        for a, b in nx.bfs_edges(network, self.nodes[0]):
            sign, _ = expected[frozenset((a, b))]
            self.phase[b] = self.phase[a] ^ network[a][b]["sign"] ^ sign
        for (a, b), (sign, copies) in expected.items():
            data = network[a][b]
            if data["copies"] != copies or self.phase[a]^self.phase[b]^data["sign"] != sign:
                raise ValueError("incorrect repetition or incompatible signs")

    def read_pins(self, physical):
        bits = np.zeros(len(self.native.sites), dtype=np.uint8)
        phase = set()
        for vertex in self.pinned:
            block = self.bundle_sites[vertex]
            for j in block:
                value = physical[self.native.sites[j]]
                if value not in (0,1):
                    raise ValueError("nonbit frame")
                bits[j] = 1^value
            if int(bits[list(block)].sum()) % 2:
                phase.add(vertex)
        common, = {self.phase[p] ^ int(p in phase) for p in self.attached.values()}
        return to_int(bits), common

    def condition(self, frame, weight=None):
        fixed, common = frame
        gauge = {v:t^common for v,t in self.phase.items()}
        if weight is None:
            weight = grid_weight(COLD_CELL)**(2*self.n+31)
        law = OrdinarySpinLaw(self.graph, self.nodes, self.ends, gauge, 0, weight)
        colors = nx.bipartite.color(self.graph)
        law.shore = sum(y<<x for x,y in colors.items())
        law.uncut = 0
        return SimpleNamespace(spins=law, sites=len(self.native.sites), gauge=gauge,
                               fixed_word=fixed, nodes=self.nodes, bundle_sites=self.bundle_sites)


def repair(reader, model, named):
    """Keep the taps and every spin. Align one side of each whole-bundle comparison.

    This is a deterministic verifier control, not a sample with the original law.
    Input named must be an actual exterior returned by the model.
    """
    native, fiber = reader.native, model.fiber
    raw = np.unpackbits(np.frombuffer(named.to_bytes((len(native.sites)+7)//8, "little"),
                                     dtype=np.uint8), bitorder="little")
    exterior = native.source[native.order, 1:].reshape(-1,60)
    signs = np.zeros(len(native.sites),dtype=np.uint8)
    np.bitwise_or.at(signs,native.ext.ravel(),np.where(exterior<0,2,1).astype(np.uint8).ravel())
    result = raw.copy()

    def align(i):
        sites = np.asarray(fiber.bundles[i])
        values = signs[sites]
        mixed = np.flatnonzero(values == 3)
        if len(mixed)>1:
            raise ValueError("multiple mixed-sign names")
        pivot = sites[mixed[0] if len(mixed) else 0]
        result[sites] = (values==2)
        result[pivot] ^= np.bitwise_xor.reduce(result[sites]^raw[sites])

    for i in fiber.singles:
        align(i)
    for i, entries in fiber.pairs.items():
        align(i)
        for a,b,t in entries:
            result[b] = int(result[a]) ^ t
    # The bundle containing both output names has not changed at any lane.
    blocks = np.asarray(fiber.bundles)
    if np.bitwise_xor.reduce((result^raw)[blocks],axis=1).any():
        raise ArithmeticError("changed spin")
    return to_int(result)
