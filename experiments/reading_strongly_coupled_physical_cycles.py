"""Index hidden rail orders on an extensive-width signed graph and recover their exact physical law."""

from fractions import Fraction as F
from math import ceil
from random import SystemRandom

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing
from passive_packet_perfect_sample import coin
from physical_cycles_with_dominant_rails import PhysicalRails
from sampler_local_views import mgg_edges
from sampling_bounded_opposition_cycles import from_opposition_cycle_clauses, rate_bounds
from sat_bit_from_ordered_neutral_cycles import RepeatedCutOrder


def simple_margulis(side):
    """Collapse loops and parallel pairs for a simple degree-eight expanding graph."""
    if type(side) is not int or side < 2:
        raise ValueError("use a square of side at least two")
    return tuple(sorted({tuple(sorted((i, j))) for i, j in mgg_edges(side)}))


def certified_length(vertices, spacer):
    """A half-cycle length sufficient for concentration when the verified local remainder test also holds."""
    if min(vertices, spacer) < 1:
        raise ValueError("expected a positive cycle count and spacer size")
    gain = GAIN*F(3, 1024**(spacer+1)-1)
    return 32*ceil((vertices.bit_length()+4)/gain)


def physical_comparison_bounds(a, j, spacer, selectors):
    """Native gain, local error per parity, and canonical comparison error at fixed strengths."""
    # Each block of 1775 original work repetitions reduces the odds by more than half.
    if 2559**1775*2 > 2560**1775 or a//1775 < 96 or j < 15 or j % 5:
        raise ValueError("the original cold work and selector certificate is required")
    lam_bound = F(1, 1 << 96)
    xi = lam_bound**(2*j//5-5)
    theta = F(3, 1024**(spacer+1)-1)
    gain = GAIN*theta
    zeta, delta = rate_bounds(a, j, spacer)
    kappa = F(3, 1024**spacer-1)
    if (zeta > F(1, 64) or (a*(7+8*j)+1)*kappa >= F(1, 101) or
            2*(a*(5+16*j)+1)*kappa >= F(1, 2) or (1+kappa)**2-1 >= F(1, 64*1024)):
        raise ValueError("the proposed fixed strengths exceed the certified host or spacer rates")
    local = 120*xi+12*zeta*delta
    # A weaker bound after this cutoff keeps large indexed rings computable without allocating 2^N.
    cap_bits = (ceil(1024/gain)).bit_length()+8
    majority = F(4, 1 << min(selectors, cap_bits))
    return gain, local, majority


class CoupledRailOrder:
    """Public signed graph, fixed matching cycles, and one unread physical unary sign per vertex."""
    def __init__(self, vertices, edges, half_length, replicas, repeats, coupling, spacer):
        self.vertices, self.edges = vertices, tuple(tuple(e) for e in edges)
        self.half_length, self.replicas, self.spacer = half_length, replicas, spacer
        if (min(vertices, half_length, replicas, spacer) < 1 or
                any(len(e) != 3 or not 0 <= e[0] < e[1] < vertices or e[2] not in (0,1) for e in self.edges) or
                len({(i, j) for i, j, t in self.edges}) != len(self.edges)):
            raise ValueError("use a simple signed graph and positive physical sizes")
        self.width = 2*vertices*half_length
        self.ring = PrintedXorRing(self.width, repeats, coupling)
        used = [0]*vertices
        self.term_ports = []
        for i, j, twist in self.edges:
            self.term_ports.append((2*(i*half_length+used[i]), 2*(j*half_length+used[j])+twist))
            used[i] += replicas
            used[j] += replicas
        if any(s >= half_length for s in used):
            raise ValueError("each cycle must retain unary sites on both rails")
        self.used = tuple(used)
        self.term_offsets = tuple(i*replicas for i in range(len(self.edges)+1))
        self.coupled_intervals = [(2*i*half_length, 2*(i*half_length+s)) for i, s in enumerate(used) if s]
        self.unary_ranges = [(2*(i*half_length+s), 2*(half_length-s)) for i, s in enumerate(used)]
        self.order = RepeatedCutOrder(self, self.ring, unary_stride=1)

    def position_site(self, pos):
        if not 2*self.order.pair_work <= pos < 2*self.order.cross_work:
            return None
        rank = (pos-2*self.order.pair_work)//(4*CONTROLS)
        return self.order.unary.at(rank)

    def original(self, pos, hidden):
        if not 0 <= hidden < 1 << self.vertices:
            raise ValueError("hidden rail mask is outside the supplied graph")
        site = self.position_site(pos)
        if site is not None:
            i = site//(2*self.half_length)
            switched = ((hidden >> i) ^ site) & 1
            if not switched:
                place = pos % 4
                pos += (0, 1, -1, 0)[place]
        return self.order.original(pos)

    def row(self, pos, hidden):
        return self.ring.row(self.original(pos, hidden))

    def query_address(self, vertex):
        if vertex not in range(self.vertices):
            raise ValueError("unknown hidden sign")
        return 2*self.order.pair_work+4*CONTROLS*self.order.unary.before[vertex]+1

    def complete_mask(self, row_at, queried, rng):
        """Read the specified individual row positions once and independently guess the other signs."""
        queried = tuple(queried)
        if len(set(queried)) != len(queried) or any(i not in range(self.vertices) for i in queried):
            raise ValueError("choose distinct known sign probes")
        selected = frozenset(queried)
        hidden = 0
        for i in range(self.vertices):
            if i not in selected:
                hidden |= rng.randrange(2) << i
                continue
            pos = self.query_address(i)
            answer = tuple(row_at(pos))
            on = self.ring.row(self.order.original(pos))
            off = self.ring.row(self.order.original(pos+1))
            if on == off or answer not in (on, off):
                raise ValueError("the queried row is outside the promised buffered family")
            hidden |= int(answer == on) << i
        return hidden

    def nominal_score(self, word, hidden):
        unary = sum((self.half_length-s)*int(((word ^ hidden) >> i & 1) == 0) for i, s in enumerate(self.used))
        satisfied = sum(((word >> i ^ word >> j) & 1) == t for i, j, t in self.edges)
        return unary+self.replicas*satisfied

    def certificate(self):
        gain, local, majority = physical_comparison_bounds(
            self.ring.repeats, self.ring.coupling, self.spacer, self.ring.selectors)
        error = self.half_length*(576*F(1, 1 << 96)*gain+2*local)+majority
        margins = [(self.half_length-2*s)*gain-error for s in self.used]
        if min(margins) < 0:
            raise ValueError("these fields do not certify the preferred orientation at every exterior")
        roots = tuple(F(1, 1 << (m//2)) for m in margins)
        return dict(gain=gain, error=error, margins=tuple(margins), roots=roots,
                    mixed=2*self.replicas*gain-2*error)

    def matchings(self):
        """Give the two opposed lists using the printed parent pair for each physical parity."""
        def edge(v):
            return v+1, v+2
        first, last = [], []
        b = self.half_length
        for i in range(self.vertices):
            start = 2*i*b
            for j in range(b):
                first.append((edge(start+2*j), edge(start+2*j+1)))
                last.append((edge(start+2*j+1), edge(start+(2*j+2)%(2*b))))
        return first, last

    def physical(self, hidden, *, parent_pins=None, parity_pins=None):
        roots = self.certificate()['roots']
        rows = (self.row(j, hidden) for j in range(self.ring.total))
        first, last = self.matchings()
        path = from_opposition_cycle_clauses(rows, self.spacer, self.ring.total-2, first, last, parent_pins, cutoff=0)
        anchor = path.cycle_pins({2*i*self.half_length: hidden >> i & 1 for i in range(self.vertices)})
        preferred = sum(h << i for i, h in anchor.items())
        ordered = [None]*len(roots)
        for i, root in enumerate(roots):
            coordinate, _ = path.coordinate[2*i*self.half_length]
            ordered[coordinate] = root
        return PhysicalRails(path, preferred, ordered, parity_pins)

    def from_rows(self, row_at, *, parent_pins=None, parity_pins=None):
        """Recover all signs from named rows and prepare the true sampler and deterministic counter."""
        hidden = self.complete_mask(row_at, range(self.vertices), None)
        return self.physical(hidden, parent_pins=parent_pins, parity_pins=parity_pins)

    def draw_with_reads(self, row_at, queried, rng=None):
        """A fresh mask guess and full microscopic draw, using only the requested actual row queries."""
        rng = SystemRandom() if rng is None else rng
        hidden = self.complete_mask(row_at, queried, rng)
        return self.physical(hidden).prepare_sampler()(rng)

    def draw_with_mean_reads(self, row_at, expected, rng=None):
        """Spend the prescribed expected budget on a full read with probability expected/q."""
        rng = SystemRandom() if rng is None else rng
        expected = F(expected)
        if not 0 <= expected <= self.vertices:
            raise ValueError("expected read budget must lie between zero and the number of signs")
        queried = range(self.vertices) if coin(expected/self.vertices, rng) else ()
        return self.draw_with_reads(row_at, queried, rng)
