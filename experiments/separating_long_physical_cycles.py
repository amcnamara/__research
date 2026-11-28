"""Pack long opposition cycles using the physical mark neighborhoods of a printed path."""

from collections import defaultdict
from fractions import Fraction as F

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing
from sampling_bounded_opposition_cycles import rate_bounds
from summing_linked_cycle_marks import cooling_depth


class BufferedUnaryOrder:
    """Change only the middle two occurrences in selected four-row physical macros."""
    def __init__(self, ring, marked=()):
        self.ring = ring
        self.permutation = ring.layout((), range(ring.sites))
        self.marked = frozenset(marked)
        if any(e not in range(ring.sites) for e in self.marked):
            raise ValueError("unknown physical path parity")

    def switched(self, position):
        return position < 4*CONTROLS*self.ring.sites and position//(4*CONTROLS) in self.marked

    def original(self, position):
        return self.permutation.original(position, self.switched(position))

    def position(self, original):
        base = self.permutation.position(original, False)
        return self.permutation.position(original, self.switched(base))

    def rows(self):
        return (self.ring.row(self.original(j)) for j in range(self.ring.total))


class ZonePacking:
    """Balls in the union of enlarged output-block and free-parent cliques."""
    def __init__(self, stage, safety_margin=0):
        if safety_margin not in (0, 1):
            raise ValueError("the supported row displacements are zero and one")
        self.selectors = n = stage.base.n
        self.spacers = m = len(stage.base.letters)
        def expand(zone):
            if safety_margin == 0:
                return frozenset(zone)
            return frozenset(u for v in zone for u in (
                (v,) if v < n else tuple(n+(v-n+j) % m for j in (-1, 0, 1))))
        self.cliques = [expand(c) for c in (*stage.zones, *stage.parent_zones)]
        self.zones = self.cliques[:len(stage.edge_groups)]
        self.members = defaultdict(list)
        for j, group in enumerate(self.cliques):
            for v in group:
                self.members[v].append(j)
        self.reads = defaultdict(set)
        for e, zone in enumerate(self.zones):
            for v in zone:
                self.reads[v].add(e)

    def ball(self, origins, radius):
        if radius < 0:
            raise ValueError("a neighborhood radius must be nonnegative")
        seen = frontier = set(origins)
        used = set()
        for _ in range(radius):
            adjacent = {j for v in frontier for j in self.members[v]}-used
            if not adjacent:
                break
            used.update(adjacent)
            frontier = set().union(*(self.cliques[j] for j in adjacent))-seen
            seen = seen | frontier
        return seen

    def choose(self, count, depth):
        if type(count) is not int or type(depth) is not int or min(count, depth) < 0:
            raise ValueError("use a nonnegative depth and requested site count")
        chosen, forbidden = [], set()
        for e, zone in enumerate(self.zones):
            if len(chosen) == count:
                break
            if e in forbidden:
                continue
            chosen.append(e)
            if depth:
                for v in self.ball(zone, depth-1):
                    forbidden.update(self.reads[v])
        if len(chosen) != count:
            raise ValueError("the greedy packing has too few sites at this depth")
        return tuple(chosen)


def packed_matchings(sites, chosen, count, half_length):
    """Partition the packed sites into requested long cycles and the others into one background cycle."""
    chosen = tuple(chosen)
    if (count < 1 or half_length < 1 or len(chosen) != 2*count*half_length
            or len(set(chosen)) != len(chosen) or any(v not in range(sites) for v in chosen)):
        raise ValueError("expected distinct physical sites for every specified foreground cycle")
    used = set(chosen)
    background = tuple(v for v in range(sites) if v not in used)
    if len(background) < 2 or len(background) % 2:
        raise ValueError("the background must have positive even length")
    cycles = tuple(chosen[j:j+2*half_length] for j in range(0, len(chosen), 2*half_length))+(background,)
    first = tuple(pair for c in cycles for pair in zip(c[::2], c[1::2]))
    last = tuple(pair for c in cycles for pair in zip(c[1::2], c[2::2]+c[:1]))
    return cycles, first, last


def marked_rails(cycles, hidden):
    if len(hidden) != len(cycles)-1 or any(b not in (0, 1) for b in hidden):
        raise ValueError("each foreground cycle needs one hidden orientation")
    return frozenset(v for cycle, bit in zip(cycles, hidden) for v in cycle[bit::2])


def inventory_certificate(sites, repeats, coupling):
    """An order-uniform numerical bound, using only the indexed size and original strength inventory."""
    if coupling < 15 or coupling % 5:
        raise ValueError("use the certified original equality strengths")
    ring = PrintedXorRing(sites, repeats, coupling)
    theta = F(3, 1024**(coupling+1)-1)
    xi = F(1, 1 << (96*(2*coupling//5-5)))
    zeta, delta = rate_bounds(repeats, coupling, coupling)
    degree = 1204 + 8072*repeats+max(2016*repeats, (32*coupling+1010)*repeats+2)
    area = 120+1008*repeats
    d = cooling_depth(ring.selectors*xi+ring.total*theta, zeta)
    forbidden = 18*area*(9*degree)**d
    error = 120*xi+12*zeta*delta
    return dict(depth=d, forbidden=forbidden, field=GAIN*theta/4, small_error=error <= GAIN*theta/16,
                closed_degree=degree, area=area, selectors=ring.selectors, rows=ring.total)
