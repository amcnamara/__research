"""Full physical sampling of opposed edge pairs parametrized by independent affine face bits."""

from fractions import Fraction as F
from functools import cached_property, lru_cache
from itertools import product
from random import SystemRandom

from affine_physical_xor_path import AffineParityPath, local_interval, sites
from known_parent_xor_gas import BITS, WeightedGas, chart_factors, chart_selector
from planar_physical_parity_joins import tree_join
from xor_output_parity_path import from_parity_clauses


def square_grid(rows, columns, odd, *, periodic=False):
    """Return row-major graph edges, a particular join, a face basis and the number of winding bits."""
    if min(rows, columns) < (3 if periodic else 1):
        raise ValueError("a rectangle needs positive sizes and a simple torus needs sizes at least three")
    charges = set(odd)
    if any(r not in range(rows) or c not in range(columns) for r, c in charges):
        raise ValueError("an odd vertex falls outside the grid")
    def vertex(r, c):
        return (r % rows)*columns+(c % columns)
    edges = []
    for r in range(rows):
        for c in range(columns):
            v = vertex(r, c)
            if periodic or c+1 < columns:
                edges.append((v, vertex(r, c+1)))
            if periodic or r+1 < rows:
                edges.append((v, vertex(r+1, c)))
    incident = [[] for _ in range(rows*columns)]
    lookup = {}
    for i, (a, b) in enumerate(edges):
        incident[a].append(i)
        incident[b].append(i)
        lookup[frozenset((a, b))] = 1 << i
    anchor = tree_join(incident, edges, {vertex(r, c) for r, c in charges})
    def cycle(vertices):
        return sum(lookup[frozenset((v, w))] for v, w in zip(vertices, vertices[1:]+vertices[:1]))
    faces = [cycle([vertex(r, c), vertex(r, c+1), vertex(r+1, c+1), vertex(r+1, c)])
             for r in range(rows if periodic else rows-1) for c in range(columns if periodic else columns-1)]
    if periodic:
        faces.pop()
        faces += [cycle([vertex(0, c) for c in range(columns)]), cycle([vertex(r, 0) for r in range(rows)])]
    return tuple(edges), sum(1 << e for e in anchor), tuple(faces), 2 if periodic else 0


class FacePath:
    """The final long_count generators are enumerated as separate chart labels."""

    def __init__(self, raw, pairs, origin, generators, long_count=0):
        self.local, self.pairs = raw, tuple(map(tuple, pairs))
        self.origin, self.generators = origin, tuple(generators)
        st = raw.stage
        width = len(st.edge_groups)
        if (not self.pairs or any(len(pair) != 2 for pair in self.pairs)
                or sorted(e for pair in self.pairs for e in pair) != list(range(width))):
            raise ValueError("opposed pairs must partition the physical path edges")
        if any(z is not None for z in st.targets[:width]):
            raise ValueError("this constructor starts with unobserved physical parities")
        signs = [sum(st.base.groups[g].table[0] for g in gs) % 2 for gs in st.edge_groups]
        if any(signs[i] != signs[j] for i, j in self.pairs):
            raise ValueError("the two opposed orientations must have equal reference mass in both phases")
        if not 0 <= origin < 1 << len(self.pairs) or not 0 <= long_count <= len(self.generators):
            raise ValueError("invalid initial orientation or number of winding generators")
        self.local_count = len(self.generators)-long_count
        self.pivots = {}
        for j, generator in enumerate(self.generators):
            if not 0 < generator < 1 << len(self.pairs):
                raise ValueError("invalid orientation generator")
            v, combination = generator, 1 << j
            while v:
                pivot = v.bit_length()-1
                if pivot not in self.pivots:
                    self.pivots[pivot] = v, combination
                    break
                mask, labels = self.pivots[pivot]
                v ^= mask
                combination ^= labels
            else:
                raise ValueError("the supplied orientation generators must be independent")
        physical = AffineParityPath(raw, [])
        full = (1 << width)-1
        self.fixed = lru_cache(maxsize=8)(lambda word: physical.stage_at(full, word))
        read = [set() for _ in st.base.ports]
        zones = []
        for j, face in enumerate(self.generators[:self.local_count]):
            zone = frozenset().union(*(st.zones[e] for i in sites(face) for e in self.pairs[i]))
            zones.append(zone)
            for v in zone:
                read[v].add(j)
        self.read = tuple(map(frozenset, read))
        self.zones = tuple(zones)
        selector_rate = min(st.base.penalty, F(1, 2**96)) if st.base.n == 1 else st.base.penalty
        self.rates = (selector_rate,)*st.base.n+(st.theta,)*len(st.base.letters)
        closed = self.fixed(self.raw_word(0))
        self.references = tuple(closed.reference(b) for b in BITS)

    def neighbors(self, v):
        return (self.local.stage.port(v) | frozenset().union(*(self.zones[j] for j in self.read[v])))-{v}

    @cached_property
    def ports(self):
        return tuple(self.neighbors(v) for v in range(len(self.read)))

    def orientation(self, coordinates):
        if not 0 <= coordinates < 1 << len(self.generators):
            raise ValueError("face coordinates fall outside the supplied basis")
        value = self.origin
        for j in sites(coordinates):
            value ^= self.generators[j]
        return value

    def raw_word(self, coordinates):
        orientation = self.orientation(coordinates)
        return sum(1 << (left if orientation >> i & 1 else right)
                   for i, (left, right) in enumerate(self.pairs))

    def coordinates(self, word):
        if not 0 <= word < 1 << (2*len(self.pairs)):
            return None
        orientation = 0
        for i, (left, right) in enumerate(self.pairs):
            bit = word >> left & 1
            if bit == (word >> right & 1):
                return None
            orientation |= bit << i
        v, coordinates = self.origin ^ orientation, 0
        while v:
            pair = self.pivots.get(v.bit_length()-1)
            if pair is None:
                return None
            v ^= pair[0]
            coordinates ^= pair[1]
        return coordinates

    def charts(self, pins):
        pins = {} if pins is None else dict(pins)
        if any(j not in range(len(self.generators)) or bit not in BITS for j, bit in pins.items()):
            raise ValueError("invalid face coordinate pin")
        long = [j for j in range(self.local_count, len(self.generators)) if j not in pins]
        for values in product(BITS, repeat=len(long)):
            fixed = pins | dict(zip(long, values))
            for phase in BITS:
                yield FaceChart(self, phase, fixed)

    def prepare_sampler(self, pins=None):
        charts = list(self.charts(pins))
        gases = [chart.gas() for chart in charts]
        choose = chart_selector(gases, [chart.reference for chart in charts])
        st = self.local.stage

        def draw(rng=None):
            rng = SystemRandom() if rng is None else rng
            while True:
                label = choose(rng)
                chart = charts[label]
                parts = gases[label].sample(gases[label].host, rng)
                tau, _ = st.base.objects(chart.phase, frozenset().union(*parts))
                if chart.phase == int(2*sum(tau) > st.base.n):
                    break
            coordinates = chart.complete_faces(parts, rng)
            parents, full = self.fixed(self.raw_word(coordinates)).prepare_full_sampler()(rng)
            return self.local.body.named_draw(parents, full)
        return draw

    def count_interval(self, epsilon, pins=None):
        epsilon = F(epsilon)
        if not 0 < epsilon <= 1:
            raise ValueError("relative tolerance must be in (0,1]")
        st = self.local.stage
        charts = list(self.charts(pins))
        if st.base.n > 1 and epsilon < F(4, 1 << st.base.n):
            # Each winding label appears once per phase; exact_count already includes both phases.
            value = 0
            for chart in charts[::2]:
                for values in product(BITS, repeat=len(chart.free)):
                    coords = chart.baseline | sum(bit << j for bit, j in zip(values, chart.free))
                    value += self.fixed(self.raw_word(coords)).exact_count()
            return value, value
        lower = upper = F(0)
        for chart in charts:
            gas = chart.gas()
            lo = hi = chart.reference
            for _, _, left, right in chart_factors(gas, epsilon/(8*len(gas.host))):
                lo *= left
                hi *= right
            lower += lo
            upper += hi
        retained = F(1) if st.base.n == 1 else 1-F(1, 1 << st.base.n)
        return st.scale*retained*lower, st.scale*upper

    def observation_probability(self, epsilon, pins=None):
        eta = F(epsilon)/4
        lo, hi = self.count_interval(eta, pins)
        base_lo, base_hi = local_interval(self.local.stage, eta)
        return F(lo, base_hi), min(F(1), F(hi, base_lo))

    def atom_probability(self, parents, completion, epsilon, pins=None):
        st = self.local.stage
        work = completion[1]
        word = sum((sum(work[g][0] for g in gs) % 2) << i for i, gs in enumerate(st.edge_groups))
        coordinates = self.coordinates(word)
        if coordinates is None or any(coordinates >> j & 1 != bit for j, bit in (pins or {}).items()):
            return F(0), F(0)
        mass = st.atom_weight(parents, completion)
        lo, hi = self.count_interval(epsilon, pins)
        return F(mass, hi), min(F(1), F(mass, lo))


class FaceChart:
    def __init__(self, path, phase, pins):
        self.path, self.phase = path, phase
        self.free = tuple(j for j in range(path.local_count) if j not in pins)
        self.pinned = frozenset(pins)
        self.baseline = sum(bit << j for j, bit in pins.items())
        self.reference = path.references[phase]*(1 << len(self.free))

    def reads(self, component):
        return tuple(sorted(frozenset().union(*(self.path.read[v] for v in component))-self.pinned))

    def activity(self, component):
        free = self.reads(component)
        total = F(0)
        for values in product(BITS, repeat=len(free)):
            coords = self.baseline | sum(bit << j for j, bit in zip(free, values))
            st = self.path.fixed(self.path.raw_word(coords))
            total += st.activity(self.phase, component)
        return total/(1 << len(free))

    def trial(self, component, rng):
        free = self.reads(component)
        flags = sum(rng.randrange(2) << j for j in free)
        st = self.path.fixed(self.path.raw_word(self.baseline | flags))
        return flags if st.trial(self.phase, component, rng, selector_rate=self.path.rates[0]) is not None else None

    def gas(self):
        return WeightedGas(self.path.ports, self.path.rates, self.activity,
                           lambda component, rng: self.trial(component, rng) is not None)

    def complete_faces(self, parts, rng):
        coordinates = self.baseline
        unread = set(self.free)
        for component in parts:
            flags = self.trial(component, rng)
            while flags is None:
                flags = self.trial(component, rng)
            coordinates |= flags
            unread.difference_update(self.reads(component))
        return coordinates | sum(rng.randrange(2) << j for j in sorted(unread))


def from_grid_face_clauses(clauses, spacer, demand_after, rows, columns, odd, pairs, parent_pins=None,
                           demand_step=None, periodic=False):
    """One pair of named physical path edges per grid edge, in square_grid order."""
    edges, origin, faces, long = square_grid(rows, columns, odd, periodic=periodic)
    if len(pairs) != len(edges):
        raise ValueError("each logical grid edge needs a pair of physical parities")
    raw = from_parity_clauses(clauses, spacer, demand_after, {}, parent_pins, demand_step)
    st, body = raw.stage, raw.body
    names = {frozenset(body.parent_ids[j] for j in st.scopes[i]): i for i in range(len(st.edge_groups))}
    indexed = [tuple(names[frozenset(edge)] for edge in pair) for pair in pairs]
    return FacePath(raw, indexed, origin, faces, long)
