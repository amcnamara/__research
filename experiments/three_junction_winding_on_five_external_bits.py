"""Windability of five-bit tables and exact physical sampling after summing a three-scope path."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import gcd, prod
from random import SystemRandom

from degree_matching_for_three_junction_paths import minimum_cost_end_pairs, select_end_pairs, tied_packet_centers

from paired_winding_at_native_junctions import as_index, native_signature, windable
from perfect_fano_winding import exact_boundary, exact_choice
from thermal_fano_exterior_sampling import ceil_log2
from thermal_fano_released_ports import TableLaw
from winding_at_signed_five_row_junctions import (
    BITS, COLD, TRIPLES, complete_source_word, signed_groups, thermal_table,
)


@cache
def five_orbits():
    """The four complementary classes per orbit of a singleton and two disjoint pairs."""
    columns = []
    for single in range(5):
        other = [i for i in range(5) if i != single]
        for mate in other[1:]:
            a = (1 << other[0]) | (1 << mate)
            b = 31 ^ (1 << single) ^ a
            cosets = {tuple(sorted(min(y, y^31) for y in (x, x^a, x^b, x^a^b)))
                      for x in range(16)}
            columns.extend(sorted(cosets))
    return tuple(columns)


def five_cone(products):
    """Return an exact feasible ray decomposition or a separating linear functional."""
    if len(products) != 16 or min(products) < 0:
        raise ValueError("expected sixteen nonnegative complementary products")
    rays = five_orbits()
    m, c = len(products), len(rays)
    # Phase I starts with the sixteen artificial identity columns. Bland's rule also
    # handles zero products and degenerate optima without a numerical tolerance.
    table = [[F(i in ray) for ray in rays]+[F(i == j) for j in range(m)] for i in range(m)]
    rhs = list(products)
    basis = list(range(c, c+m))
    while True:
        artificial = [i for i, col in enumerate(basis) if col >= c]
        if not any(rhs[i] for i in artificial):
            return {col: rhs[i] for i, col in enumerate(basis) if rhs[i]}, None
        entering = next((j for j in range(c+m) if (j >= c)-sum(table[i][j] for i in artificial) < 0), None)
        if entering is None:
            dual = tuple(sum(table[i][c+j] for i in artificial) for j in range(m))
            return None, dual
        leave = min((i for i in range(m) if table[i][entering] > 0),
                    key=lambda i: (rhs[i]/table[i][entering], basis[i]))
        pivot = table[leave][entering]
        table[leave] = [a/pivot for a in table[leave]]
        rhs[leave] /= pivot
        for i in range(m):
            factor = table[i][entering]
            if i != leave and factor:
                table[i] = [a-factor*b for a, b in zip(table[i], table[leave])]
                rhs[i] -= factor*rhs[leave]
        basis[leave] = entering


@cache
def pinned_product_rows():
    rows = []
    for mask in range(32):
        degree = mask.bit_count()
        if degree not in (3, 4):
            continue
        groups = defaultdict(list)
        for x in range(32):
            if x < (x^mask):
                parity = (x & mask).bit_count() % 2 if degree == 4 else 0
                groups[x & (31^mask), parity].append(x)
        rows.extend((mask, tuple(indices)) for indices in groups.values())
    return tuple(rows)


@cache
def windable_up_to_five(values):
    if not values or min(values) < 0:
        raise ValueError("winding entries must be nonnegative")
    if len(values) in (1, 2, 4, 8, 16):
        return windable(values)
    if len(values) != 32:
        raise ValueError("expected a nonnegative Boolean table on at most five bits")
    for mask, indices in pinned_product_rows():
        row = [values[x]*values[x^mask] for x in indices]
        if 2*max(row) > sum(row):
            return False
    weights, _ = five_cone(tuple(values[x]*values[x^31] for x in range(16)))
    return weights is not None


@cache
def scaled_signature(counts, hs):
    # A batch containing all eight corners has the same likelihood at every raw word.
    uniform = min(counts)
    residual = tuple(c-uniform for c in counts)
    copies = gcd(*residual)
    if copies > 1:
        primitive, base = native_signature(tuple(c//copies for c in residual), hs)
        values, scale = tuple(v**copies for v in primitive), base**copies
    else:
        values, scale = native_signature(residual, hs)
    if uniform:
        scale *= (hs[0]*hs[1]**3*hs[2]**3*hs[3])**uniform
    return values, scale


def reorder(scope, values, order):
    indices = [order.index(v) for v in scope]
    return tuple(values[as_index(bits[j] for j in indices)] for bits in TRIPLES)


@cache
def path_terms(left, middle, right, fixed):
    entries = []
    for x in range(32):
        a, b, c = x >> 3, (x >> 2) & 1, x & 3
        terms = tuple(left[2*a+u]*middle[4*u+2*b+v]*right[4*v+c]
                      if all(p is None or p == z for p, z in zip(fixed, (u, v))) else 0
                      for u, v in product(BITS, repeat=2))
        entries.append(terms)
    return tuple(entries)


class JoinedPath:
    def __init__(self, internal, incidences, signatures, pins, *, require_windable=True):
        u, v = internal
        ends_u, ends_v = set(incidences[u]), set(incidences[v])
        common = ends_u & ends_v
        if u == v or len(ends_u) != 2 or len(ends_v) != 2 or len(common) != 1:
            raise ValueError("two different internal edges must determine one middle scope")
        middle, = common
        left, = ends_u-common
        right, = ends_v-common
        if set(left) & set(right) or set(left) & set(middle) != {u} or set(right) & set(middle) != {v}:
            raise ValueError("the three chosen scopes must form an induced path")
        self.scopes = (left, middle, right)
        self.internal = (u, v)
        a, b = (j for j in left if j != u)
        c, = (j for j in middle if j not in (u, v))
        d, e = (j for j in right if j != v)
        self.boundary = (a, b, c, d, e)
        self.external = tuple(j for j in self.boundary if j not in pins)
        ordered = [reorder(scope, signatures[scope], order)
                   for scope, order in zip(self.scopes, ((a, b, u), (u, c, v), (v, d, e)))]
        self.ordered = tuple(ordered)
        self.terms = path_terms(*ordered, tuple(pins.get(j) for j in self.internal))
        table = {}
        for bits in product(BITS, repeat=len(self.external)):
            word = pins | dict(zip(self.external, bits))
            table[bits] = F(sum(self.terms[as_index(word[j] for j in self.boundary)]))
        self.table = table
        if require_windable and not self.windable():
            raise ValueError("the five-bit path contraction fails a winding constraint")

    def windable(self):
        return windable_up_to_five(tuple(int(x) for x in self.table.values()))

    def restore(self, word, rng):
        weights = self.terms[as_index(word[j] for j in self.boundary)]
        pair = exact_choice(tuple(product(BITS, repeat=2)), weights, rng)
        return dict(zip(self.internal, pair))


def passes_internal_pins(path, pins):
    """With one interior pin, only the three-bit factor on its far side needs a test."""
    if any(v in pins for v in path.internal):
        # The constructor tested the supplied evidence. Pinning both interiors
        # leaves a product of two binary factors and a unary.
        return True
    a, b, c, d, e = path.boundary
    return _single_pin_tests(path.ordered, not {c, d, e} & pins.keys(), not {a, b, c} & pins.keys())


@cache
def _single_pin_tests(ordered, check_far, check_near):
    left, middle, right = ordered
    for fixed in BITS:
        if check_far:
            far = tuple(sum(middle[4*fixed+2*x+v]*right[4*v+2*y+z] for v in BITS)
                        for x,y,z in TRIPLES)
            if not windable(far):
                return False
        if check_near:
            near = tuple(sum(left[4*x+2*y+u]*middle[4*u+2*z+fixed] for u in BITS)
                         for x,y,z in TRIPLES)
            if not windable(near):
                return False
    return True


def paths_by_center_matching(groups, incidences, signatures, pins, centers, *, minimum_defects=False,
                             defect_width=None, pair_cost=None):
    """Select a fixed-role cover, optionally minimizing failures of the all-further-pins test."""
    centers = {tuple(sorted(scope)) for scope in centers}
    if not centers <= groups.keys():
        raise ValueError("center roles must name original source scopes")
    ends = groups.keys() - centers
    sites, costs = {}, {}
    for center in sorted(centers):
        neighbors = {}
        for v in center:
            for other in incidences[v]:
                if other in ends:
                    if other in neighbors:
                        raise ValueError("parallel center/end incidences are outside the simple scope graph")
                    neighbors[other] = v
        sites[center] = neighbors
        costs[center] = {}
        for near, far in combinations(sorted(neighbors), 2):
            if set(near) & set(far):
                continue
            pair = (neighbors[near], neighbors[far])
            path = JoinedPath(pair, incidences, signatures, pins, require_windable=False)
            if pair_cost is None:
                passes = path.windable() and passes_internal_pins(path, pins)
                score = int(not passes)
                if score and defect_width is not None:
                    score = 2*len(centers)+1+defect_width(path)
            else:
                score = pair_cost(path)
            costs[center][frozenset((near, far))] = score
    if minimum_defects:
        selected, _ = minimum_cost_end_pairs(ends, costs)
    else:
        menus = {c: [pair for pair, cost in table.items() if cost == 0] for c, table in costs.items()}
        selected = select_end_pairs(ends, menus)
    return tuple(tuple(sites[c][v] for v in sorted(chosen)) for c, chosen in selected.items())


def paths_by_multiplicity(groups, incidences):
    """Recognize disjoint three-scope paths along edges joining unequal raw multiplicities."""
    multiplicity = {scope: sum(counts.values()) for scope, counts in groups.items()}
    marked = defaultdict(list)
    for site, ends in incidences.items():
        if len(ends) == 2 and multiplicity[ends[0]] != multiplicity[ends[1]]:
            for scope in ends:
                marked[scope].append(site)
    return tuple(tuple(sorted(bits)) for bits in marked.values() if len(bits) == 2)


def paths_by_signed_fields(groups):
    """Read the one distinguished end port or the two distinguished middle ports."""
    middles = []
    marked_ends = Counter()
    for scope, counts in groups.items():
        slopes = [abs(sum((2 * corner[j] - 1) * k for corner, k in counts.items()))
                  for j in range(3)]
        low, mid, high = sorted(slopes)
        if low and (mid, high) == (low, 7 * low):
            marked_ends[scope[slopes.index(high)]] += 1
        elif low and (mid, high) == (3 * low, 3 * low):
            middles.append(tuple(v for v, slope in zip(scope, slopes) if slope == high))
        else:
            return ()
    internal = Counter(v for pair in middles for v in pair)
    if internal != marked_ends or any(n != 1 for n in internal.values()):
        return ()
    return tuple(middles)


def torus_paths_by_eight_cycles(scopes):
    """Recover the canonical split-torus paths using only the unsigned incidence graph."""
    incidences = defaultdict(list)
    for scope in scopes:
        for v in scope:
            incidences[v].append(scope)
    if any(len(ends) != 2 for ends in incidences.values()):
        raise ValueError("every torus bit must join two scopes")
    graph = defaultdict(dict)
    for v, (a, b) in incidences.items():
        graph[a][b] = graph[b][a] = v
    if any(len(neighbors) != 3 for neighbors in graph.values()):
        raise ValueError("expected a simple cubic scope graph")

    def cycle_count(root):
        seen = {root}

        def visit(site):
            if len(seen) == 8:
                return int(root in graph[site])
            total = 0
            for other in graph[site]:
                if other not in seen:
                    seen.add(other)
                    total += visit(other)
                    seen.remove(other)
            return total

        return visit(root) // 2

    counts = {scope: cycle_count(scope) for scope in graph}
    if set(counts.values()) != {5, 6}:
        raise ValueError("expected the two canonical torus cycle counts")
    if any(sum(counts[other] == 6 for other in graph[end]) != 1
           for end in graph if counts[end] == 5):
        raise ValueError("each torus end must have one middle neighbor")
    paths = [tuple(v for other, v in graph[middle].items() if counts[other] == 5)
             for middle in graph if counts[middle] == 6]
    if any(len(pair) != 2 for pair in paths):
        raise ValueError("each torus middle must have two end neighbors")
    return tuple(paths)


class ThreeJunctionSource:
    """Read the original clauses and keep their absolute native signature scales."""

    def __init__(self, clauses, decorated=False, pins=None, t=COLD):
        self.clauses = tuple(tuple(row) for row in clauses)
        self.decorated, self.t = decorated, F(t)
        self.pins = dict(pins or {})
        if not self.clauses or not 0 < self.t < 1:
            raise ValueError("expected nonempty source clauses and activity strictly between zero and one")
        groups = signed_groups(self.clauses)
        incidences = defaultdict(list)
        for scope in groups:
            for site in scope:
                incidences[site].append(scope)
        if any(len(ends) > 2 for ends in incidences.values()):
            raise ValueError("each source bit must occur in at most two distinct scopes")
        if not self.pins.keys() <= incidences.keys() or any(b not in BITS for b in self.pins.values()):
            raise ValueError("all pins must be Boolean values on original sites")
        hs = thermal_table(decorated, self.t)
        signatures = {}
        self.scales = Counter()
        for scope, counts in groups.items():
            values, scale = scaled_signature(tuple(counts[x] for x in TRIPLES), hs)
            signatures[scope] = values
            self.scales[scale] += 1
        self.groups, self.incidences, self.signatures = groups, incidences, signatures
        self.names = set(incidences)
        single_flip = max(max(a/b, b/a) for a, b in zip(hs, hs[1:]))
        self.flip_bits = ceil_log2(single_flip)*max(sum(counts.values()) for counts in groups.values())

    def boundary_law(self, tables):
        free = {v for scope, _ in tables for v in scope}
        g = max(1, (self.flip_bits+2)//3)
        energy = (2*len(free)*self.flip_bits+g-1)//g
        return TableLaw(tables, {}, F(1, 1 << g), energy)

    def full_scale(self):
        return (1 << (len(self.clauses)+1))*prod(s**k for s, k in self.scales.items())


class ThreeJunctionWinding(ThreeJunctionSource):
    def __init__(self, clauses, decorated=False, paths=None, pins=None, t=COLD, *, centers=None):
        super().__init__(clauses, decorated, pins, t)
        groups, incidences, signatures = self.groups, self.incidences, self.signatures
        if paths is not None and centers is not None:
            raise ValueError("supply either a path partition or its center roles")
        if paths is None:
            if centers is None:
                paths = paths_by_multiplicity(groups, incidences) or paths_by_signed_fields(groups)
                if not paths:
                    centers = tied_packet_centers(groups)
            if centers is not None:
                paths = paths_by_center_matching(groups, incidences, signatures, self.pins, centers)
        self.paths = tuple(JoinedPath(pair, incidences, signatures, self.pins) for pair in paths)
        covered = Counter(scope for path in self.paths for scope in path.scopes)
        if set(covered) != set(groups) or any(n != 1 for n in covered.values()):
            raise ValueError("supply a disjoint path partition covering every original triple")
        tables = [(path.external, path.table) for path in self.paths]
        self.boundary = self.boundary_law(tables)

    def sample_exact(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        word = self.pins | exact_boundary(self.boundary, rng)
        for path in self.paths:
            word.update(path.restore(word, rng))
        return complete_source_word(self.clauses, self.decorated, self.t, word, rng)

    def relative_partition(self, epsilon, failure, rng=None):
        counted = self.boundary.relative_partition(epsilon, failure, rng)
        return self.full_scale()*counted


def printed_path(boundary, internal, far, *, relocated=False):
    """The two promises have the same numbers of clauses at each of the three scopes."""
    a, b, c, d, e = boundary
    u, v = internal
    scopes = ((a, b, u), (u, c, v), (v, d, e))
    rows = []
    for i, scope in enumerate(scopes):
        base = (1, 2, 4)
        if i == 1:
            fields = (0, 2) if relocated else ()
        else:
            fields = (2 if i == 0 else 0,) * (2 if relocated else 3)
        for position in fields:
            base += tuple(x for x in range(8) if TRIPLES[x][position])
        corners = base+tuple(range(8))*len(base) if far else base*9
        rows.extend(tuple(-site if bit else site for site, bit in zip(scope, TRIPLES[x])) for x in corners)
    return rows


def torus_path_layout(side):
    if side < 6 or side % 2:
        raise ValueError("the torus side must be even and at least six")
    volume = side**2

    def site(i, j):
        return (i % side)*side+j % side

    for i, j in product(range(side), repeat=2):
        pos = site(i, j)
        internal = (5*volume//2+2*pos+1, 5*volume//2+2*pos+2)
        boundary = (site(i-1, j)+1, volume+site(i, j-1)+1,
                    2*volume+(i % (side//2))*side+j+1, pos+1, volume+pos+1)
        yield boundary, internal


def three_path_torus(side, far, *, relocated=False):
    rows, paths = [], []
    for boundary, internal in torus_path_layout(side):
        rows.extend(printed_path(boundary, internal, far, relocated=relocated))
        paths.append(internal)
    return tuple(rows), tuple(paths)
