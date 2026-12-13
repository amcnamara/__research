"""Read labelled triples and the two untouched names from unordered three-cycle comparisons."""

from collections import Counter, defaultdict
from fractions import Fraction

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from linear_positive_triples_on_a_programmable_prism import Program
from perfect_matchings_in_received_exact_one_prism_ports import EmptyShore, rational_index
from unordered_linear_prism_service_rows import UnorderedShore


class BundlePairs:
    """Specialized affine elimination for paired whole bundles and one tapped bundle."""

    def __init__(self, native, ref, observations, tap):
        self.ref = ref
        self.n = len(ref.nodes)
        self.bundles = []
        self.gauge = []
        address = {}
        indexed = getattr(ref, "bundle_sites", None)
        for i, v in enumerate(ref.nodes):
            sites = tuple(indices(ref.bundles[v])) if indexed is None else tuple(indexed[v])
            if len(sites) != 30:
                raise ValueError("expected thirty free lanes per spin")
            self.bundles.append(sites)
            self.gauge.append(ref.gauge[v])
            for site in sites:
                signed = native.mapping[native.sites[site]]
                address[abs(signed)] = (i, site, int(signed > 0))
        if len(address) != 30*self.n:
            raise ValueError("overlapping exterior bundles")

        def take(v):
            if v not in address:
                raise ValueError("expected distinct free measured names and two fresh names")
            return address.pop(v)

        (i, a, p), (j, b, q) = map(take, tap)
        if i != j:
            raise ValueError("taps on different spins")
        self.output = (a, b, p ^ q)
        self.internal = []
        groups = defaultdict(list)
        for (x, y), z in observations:
            u, s, c = take(x)
            v, t, d = take(y)
            if z not in (0, 1):
                raise ValueError("invalid comparison target")
            z ^= c ^ d
            if u == v:
                if i != u:
                    raise ValueError("internal comparisons off the probe")
                self.internal.append((s, t, z))
            elif u < v:
                groups[u, v].append((s, t, z))
            else:
                groups[v, u].append((t, s, z))
        if len(self.internal) != 14:
            raise ValueError("expected fourteen internal comparisons")
        self.probe = (i, p ^ q ^ self.gauge[i] ^ (sum(z for _, _, z in self.internal) % 2))
        self.pairs = {}
        self.logical = []
        paired = set()
        for (u, v), entries in groups.items():
            if len(entries) != 30 or u in paired or v in paired:
                raise ValueError("partial or reused whole-bundle links")
            paired.update((u, v))
            self.pairs[u] = entries
            rhs = self.gauge[u] ^ self.gauge[v] ^ (sum(z for _, _, z in entries) % 2)
            self.logical.append((v, (1 << u) | (1 << v), rhs))
        self.singles = set(range(self.n)) - paired - {i}
        self.logical_count = 1 << (self.n - len(groups))
        self.lift_count = 1 << (29*(self.n - len(groups)) - 14)

    def uniform_logical(self, rng):
        w = rng.getrandbits(self.n)
        for v, mask, rhs in self.logical:
            if (w & mask).bit_count() % 2 != rhs:
                w ^= 1 << v
        return w

    def lift(self, w, rng):
        """Canonical signed bit indices, in the same convention as NamedParityFiber."""
        if w < 0 or w.bit_length() > self.n or any(
                (mask & w).bit_count() % 2 != rhs for _, mask, rhs in self.logical):
            raise ValueError("unavailable spin word")
        data = bytearray(self.ref.fixed_word.to_bytes((self.ref.sites+7)//8, "little"))

        def write(site, bit):
            data[site//8] |= bit << (site%8)

        def parity_word(i):
            low = rng.getrandbits(29)
            return low | ((low.bit_count()%2 ^ (w>>i & 1) ^ self.gauge[i]) << 29)

        for i in self.singles:
            r = parity_word(i)
            for k, s in enumerate(self.bundles[i]):
                write(s, r>>k & 1)
        for i, entries in self.pairs.items():
            r = parity_word(i)
            for k, (s, t, z) in enumerate(entries):
                bit = r>>k & 1
                write(s, bit)
                write(t, bit ^ z)
        for s, t, z in self.internal:
            bit = rng.getrandbits(1)
            write(s, bit)
            write(t, bit ^ z)
        i, offset = self.probe
        a, b, delta = self.output
        bit = rng.getrandbits(1)
        write(a, bit)
        write(b, bit ^ delta ^ offset ^ (w>>i & 1))
        return int.from_bytes(data, "little")


def edge_order(law, logical):
    """Identify the directed first rail edge by link degrees. Undo any cylinder relabelling."""
    n = law.n
    side = n//2
    if side < 6 or side % 2 or n != 2*side:
        raise ValueError("expected an even circular ladder of side at least six")
    edge_id = {frozenset(e): j for j, e in enumerate(law.ends)}
    graph = nx.Graph(law.ends)
    if len(edge_id) != len(law.ends) or len(graph) != n or any(d != 3 for _, d in graph.degree):
        raise ValueError("expected a simple cubic graph")
    degrees = Counter()
    for _, mask, _ in logical:
        for site in indices(mask):
            if site < n:
                raise ValueError("comparison at a junction")
            degrees[(site-n)//12] += 1
    x, y = (set(law.ends[j]) for j in degrees if degrees[j] == 1)
    start, = x & y
    forward, = set(graph[start]) - x - y

    def squares(a, b):
        return sum(graph.has_edge(u, v) for u in graph[a] if u != b
                   for v in graph[b] if v != a)

    rail = [start, forward]
    if squares(start, forward) != 1:
        raise ValueError("control pair did not identify a directed rail")
    while len(rail) < side:
        v = rail[-1]
        u, = (a for a in graph[v] if a != rail[-2] and squares(a, v) == 1)
        rail.append(u)
    for v in rail[:side]:
        t, = (u for u in graph[v] if squares(u, v) == 2)
        rail.append(t)
    if len(set(rail)) != n:
        raise ValueError("not two disjoint rails")
    # Use exactly the enumeration used by port_layout, then verify every edge.
    order = tuple(edge_id.get(frozenset((rail[u], rail[v])))
                  for u, v in nx.circular_ladder_graph(side).edges())
    if None in order or len(order) != len(edge_id):
        raise ValueError("wrong prism closure")
    return order


class ReceivedJoin:
    """Acquire one join. Distinguish edge identities even at identical triples.

    The counter receives (triples, marker). Its two answers count selections
    omitting and including that edge, in this order. They exclude unit and lift
    multiplicities. A ground sampler returns an iterable of selected edge indices.
    """

    def __init__(self, reader, pins, observations, tap, *, weight=None):
        frame = reader.read_pins(pins)
        ref = reader.condition(frame) if weight is None else reader.condition(frame, weight)
        self.law = law = ref.spins
        if law.uncut or law.field:
            raise ValueError("requires the two homogeneous original shores")
        self.fiber = fiber = BundlePairs(reader.native, ref, observations, tap)
        order = edge_order(law, fiber.logical)
        usable = []
        for old in (law.shore, law.shore ^ ((1 << law.n)-1)):
            try:
                usable.append(UnorderedShore(law, old, fiber.logical))
            except EmptyShore:
                pass
        self.shore, = usable
        self._label(order, fiber.probe)

    def _label(self, order, probe):
        h = self.shore
        m = len(h.clauses)
        v = 9*m
        spare = len(order) - 3 - 3*v
        if m % 3 or spare < 0 or len(self.fiber.logical) != 2+4*v:
            raise ValueError("unexpected size for a three-cycle program")
        if h.unit != (1<<v)*3**(spare+3):
            raise ValueError("unexpected common completion factor")

        # Source pairs occupy consecutive old edge ordinals, then one edge per service.
        tables = [h.tables[j] for j in order]
        if any(t.roots for t in tables[:3]+tables[3+3*v:]):
            raise ValueError("unexpected measured roots on calibration or spare edges")
        source = {}
        for j in range(v):
            s, t = tables[3+2*j:5+2*j]
            r, = s.roots
            if t.roots != (r,) or r in source:
                raise ValueError("expected two edges for each source")
            source[r] = j+1
        if source.keys() != h.sign.keys():
            raise ValueError("source coverage failed")
        root = {name: r for r, name in source.items()}
        rows = [tuple(sorted(source[r] for r in t.roots)) for t in tables[3+2*v:3+3*v]]

        # The x member of each final mixed row is unique modulo three.
        nxt = []
        for row in rows[2*v//3:]:
            u, = (u for u in row if u % 3 == 1)
            nxt.append((u-1)//3)
        j, k = divmod(probe[0]-h.n, 12)
        if not 0 <= j < len(order):
            raise ValueError("probe outside edge interiors")
        t = h.tables[j]
        r, = t.roots
        if source[r] not in (1, 4):
            raise ValueError("missing ordinary or inverted first-row marker")
        self.inverted, = {a ^ h.sign[r] ^ (w>>k & 1) ^ probe[1]
                          for (a,), words in t.words.items() for w in words}
        self.program = prog = Program(tuple(nxt), bool(self.inverted))
        if (source[r] != prog.marker or not prog.advances(3)
                or rows != [tuple(sorted(row)) for row in prog.circuit().clauses]):
            raise ValueError("the numbered source does not realize the calibrated program")

        # Each class has exactly one representative in each third of the rows.
        self.labels = tuple(h.groups[root[1+3*i]] for i in range(m))
        if len(set(self.labels)) != m:
            raise ValueError("repeated class in the first third")
        triples = []
        for i, group in enumerate(self.labels):
            y = nxt[i]
            z = nxt[y]
            if any(h.groups[root[1+3*k]] != group for k in (y, z)):
                raise ValueError("source order disagrees with the unordered quotient")
            triples.append((i//3, (y-m)//3, (z-2*m)//3))
        self.triples = tuple(triples)
        self.marker = self.labels.index(h.groups[r])
        self.unit = h.unit

    def floor_counts(self, counts):
        """Number of *named* ground words in actual XOR order, with both orientations."""
        x, y = counts
        if min(x, y) < 0 or not x+y:
            raise ValueError("nonempty floor required")
        scale = self.unit * self.fiber.lift_count
        return tuple(z*scale for z in ((y, x) if self.inverted else (x, y)))

    def interval(self, counts):
        """Enclose the true positive-temperature probability of XOR one."""
        a, b = self.floor_counts(counts)
        bound = self.fiber.lift_count * self.fiber.logical_count * self.law.q
        return Fraction(b, a+b+bound), Fraction(b+bound, a+b+bound)

    def lift(self, selected, rng):
        chosen = tuple(selected)
        if len(set(chosen)) != len(chosen) or any(not 0 <= i < len(self.labels) for i in chosen):
            raise ValueError("invalid edge indices")
        w = self.shore.lift((self.labels[i] for i in chosen), rng)
        return self.fiber.lift(w, rng)

    def draw(self, counts, sample, rng):
        """Exact counts and a uniform selection sampler sample the full thermal exterior."""
        z = sum(self.floor_counts(counts)) // self.fiber.lift_count
        q = self.law.q
        while True:
            if rational_index((z, self.fiber.logical_count*q), rng) == 0:
                return self.lift(sample(rng), rng)
            w = self.fiber.uniform_logical(rng)
            d = self.law.energy(w) - self.law.floor
            if d < 0:
                raise ArithmeticError("negative gap")
            if d and rng.randrange(q.denominator**(d-1)) < q.numerator**(d-1):
                return self.fiber.lift(w, rng)
