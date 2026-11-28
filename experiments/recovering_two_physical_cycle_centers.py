"""Decode signed crossed native rows and sample both complementary physical neighborhoods."""

from collections import Counter
from fractions import Fraction as F
from functools import reduce
from math import ceil, gcd

from crossed_control_rows_on_the_xor_path import CONTROLS, PrintedXorRing
from distant_matching_signed_reference import distant_matching
from planar_rewards_from_printed_rows import control, read_groups, recover
from reading_strongly_coupled_physical_cycles import physical_comparison_bounds
from sampler_local_views import mgg_edges
from sampling_bounded_opposition_cycles import from_opposition_cycle_clauses, matching_cycles
from sat_bit_from_ordered_neutral_cycles import RepeatedCutOrder
from source_ground_certificates import is_psd, laplacian
from two_nearest_physical_cycle_centers import TwoCenterPhysicalPath


def signed_center(count, rewards, gap):
    """Recover a regular switched signed pole by shifted integer powers and verify its exact signed margin."""
    gap = F(gap)
    if count < 2 or not rewards or gap <= 0:
        raise ValueError("a positive signed gap on two or more cycles is required")
    if any(not 0 <= i <= j < count or t not in (0, 1) or type(w) is not int or w < 1
           for (i, j, t), w in rewards.items()):
        raise ValueError("expected positive integral signed pair multiplicities")
    scale = reduce(gcd, rewards.values())
    signed = [Counter() for _ in range(count)]
    degree = [0]*count
    for (i, j, twist), w in rewards.items():
        if i != j:
            weight = w//scale
            sign = -weight if twist else weight
            signed[i][j] += sign
            signed[j][i] += sign
            degree[i] += weight
            degree[j] += weight
    d = max(degree)
    if not d:
        raise ValueError("constant rewards have no signed expansion")
    gamma = gap/scale
    steps = max(1, ceil(2*d*(count.bit_length()+2)/gamma))
    # Positive diagonal padding restores regular row sums after a vertex switch with constant adverse degree.
    diagonal = [2*d-v for v in degree]
    vector = [1]+[0]*(count-1)
    for _ in range(steps):
        vector = [diagonal[i]*x+sum(w*vector[j] for j, w in signed[i].items()) for i,x in enumerate(vector)]
        common = reduce(gcd, vector)
        if common > 1:
            vector = [x//common for x in vector]
    if 0 in vector:
        raise ValueError("shifted signed power did not determine an orientation")
    pole = sum((x < 0) << i for i, x in enumerate(vector))
    conductance = {(i, j): w*(-1 if ((pole >> i ^ pole >> j) & 1) else 1)
                   for i, row in enumerate(signed) for j, w in row.items() if i < j}
    matrix = laplacian(count, conductance)
    if not is_psd([[matrix[i][j]-gamma*(int(i == j)-F(1,count)) for j in range(count)]
                   for i in range(count)]):
        raise ValueError("the recovered signed cut does not have the specified spectral margin")
    return pole, tuple(scale*v for v in degree)


def minority_certificate(ring, spacer, lengths, degree, gap):
    if not lengths or len(degree) != len(lengths) or min(lengths) < 2 or min(degree) < 0 or gap <= 0:
        raise ValueError("each cycle needs its physical length, signed degree bound and a positive gap")
    gain, local, majority = physical_comparison_bounds(ring.repeats, ring.coupling, spacer, ring.selectors)
    gamma_square = 1-F(576, 1 << 96)
    margins = tuple(gain*gamma_square*F(gap)/2-n*local-majority for n in lengths)
    if min(margins) <= 0:
        raise ValueError("a signed cut margin must dominate the physical errors on each changed cycle")
    roots = tuple(F(1, 1 << (m//2)) for m in margins)
    upper = tuple(4*gain*d+n*local+majority for d,n in zip(degree,lengths,strict=True))
    return dict(roots=roots, margins=margins, upper=upper, gain=gain, local=local, majority=majority)


class PairOnlyCycleOrder:
    """Public weighted endpoint scaffold with pair crossings, two matchings, and no unary registration."""
    def __init__(self, count, edges, replicas, repeats, coupling, spacer):
        self.count, self.edges = count, tuple(edges)
        self.replicas, self.spacer = replicas, spacer
        if (count < 2 or type(replicas) is not int or replicas < 1 or
                any(not 0 <= i < j < count or t not in (0, 1) or type(w) is not int or w < 1 for i,j,t,w in self.edges)):
            raise ValueError("choose positive replication and signed links on distinct cycle endpoints")
        degree = [0]*count
        for i,j,t,w in self.edges:
            degree[i] += w
            degree[j] += w
        if min(degree) <= 0:
            raise ValueError("each free cycle must have a registered incident link")
        self.lengths = tuple(2*replicas*d for d in degree)
        self.starts = []
        self.width = 0
        for length in self.lengths:
            self.starts.append(self.width)
            self.width += length
        self.ring = PrintedXorRing(self.width, repeats, coupling)
        used = self.starts.copy()
        self.term_ports = []
        self.term_offsets = [0]
        for i,j,t,w in self.edges:
            self.term_ports.append((used[i], used[j]+t))
            self.term_offsets.append(self.term_offsets[-1]+replicas*w)
            used[i] += 2*replicas*w
            used[j] += 2*replicas*w
        self.coupled_intervals = [(0, self.width)]
        self.unary_ranges = []
        self.order = RepeatedCutOrder(self, self.ring)

    def row(self, pos):
        return self.ring.row(self.order.original(pos))

    def _read_twist(self, k, row_at):
        """The public address of the first right endpoint reveals exactly its rail."""
        pos = 8*CONTROLS**2*self.term_offsets[k]+1
        right = control(self.ring, row_at(pos))
        if right is None or right[1] or right[0]//2 != self.term_ports[k][1]//2:
            raise ValueError("the right native control disagrees with the public endpoint template")
        return right[0] & 1

    def rewards_from_rows(self, row_at):
        """Recover each registered sign using literal positions and the public multiplicity template."""
        answer = Counter()
        for k, (i, j, _, weight) in enumerate(self.edges):
            pos = 8*CONTROLS**2*self.term_offsets[k]
            left = control(self.ring, row_at(pos))
            if left != (self.term_ports[k][0], 0):
                raise ValueError("the left native control disagrees with the public endpoint template")
            answer[i, j, self._read_twist(k, row_at)] += self.replicas*weight
        return answer

    def guess_switch(self, row_at, reads, rng):
        """On a public switching orbit read a tree prefix, then sample its unread parities fairly."""
        if type(reads) is not int or not 0 <= reads < self.count:
            raise ValueError("the tree budget must be between zero and the number of tree edges")
        adjacent = [[] for _ in range(self.count)]
        for k, (i, j, _, _) in enumerate(self.edges):
            adjacent[i].append((j, k))
            adjacent[j].append((i, k))
        queue = [0]
        seen = {0}
        switch = 0
        for i in queue:
            for j, k in adjacent[i]:
                if j in seen:
                    continue
                if len(seen) <= reads:
                    difference = self._read_twist(k, row_at) ^ self.edges[k][2]
                else:
                    difference = rng.randrange(2)
                switch |= ((switch >> i & 1) ^ difference) << j
                seen.add(j)
                queue.append(j)
        if len(seen) != self.count:
            raise ValueError("relative sign queries require a connected public graph")
        return switch

    def switched(self, switch):
        if not 0 <= switch < 1 << self.count:
            raise ValueError("unknown vertex switch")
        edges = [(i,j,t ^ ((switch >> i ^ switch >> j) & 1),w) for i,j,t,w in self.edges]
        return PairOnlyCycleOrder(self.count, edges, self.replicas, self.ring.repeats,
                                  self.ring.coupling, self.spacer)

    def draw_with_reads(self, row_at, reads, gap, rng, *, parent_pins=None, parity_pins=None):
        guessed = self.switched(self.guess_switch(row_at, reads, rng))
        target = guessed.target(guessed.row, gap, parent_pins=parent_pins, parity_pins=parity_pins)
        return target.prepare_sampler()(rng)

    def matchings(self):
        first, last = [], []
        for start,n in zip(self.starts,self.lengths):
            for j in range(0,n,2):
                first.append((start+j,start+j+1))
                last.append((start+j+1,start+(j+2)%n))
        return first, last

    def target(self, row_at, gap, *, parent_pins=None, parity_pins=None):
        rewards = self.rewards_from_rows(row_at)
        pole, degree = signed_center(self.count, rewards, gap)
        certificate = minority_certificate(self.ring, self.spacer, self.lengths, degree, gap)
        first, last = self.matchings()
        return _physical_path(self.ring, self.spacer, row_at, first, last, self.starts, pole, certificate['roots'],
                              parent_pins, parity_pins)


def _physical_path(ring, spacer, row_at, first, last, starts, pole, roots, parent_pins, parity_pins):
    def named(layer):
        return [((u+1,u+2),(v+1,v+2)) for u,v in layer]
    path = from_opposition_cycle_clauses((row_at(j) for j in range(ring.total)), spacer, ring.total-2,
                                        named(first), named(last), parent_pins, cutoff=0)
    labels = path.cycle_pins({e: pole >> i & 1 for i,e in enumerate(starts)})
    reference = sum(b << i for i,b in labels.items())
    ordered = [None]*len(roots)
    for e,r in zip(starts,roots,strict=True):
        ordered[path.coordinate[e][0]] = r
    return TwoCenterPhysicalPath(path,reference,ordered,parity_pins)


def from_crossed_rows(ring, spacer, row_at, first, last, gap, *, parent_pins=None, parity_pins=None, verify_word=False):
    """Read all pair groups and recover the cycles directly from the two opposed physical lists."""
    first, last = tuple(first), tuple(last)
    raw, unary = read_groups(ring, row_at, verify_word)
    if unary:
        raise ValueError("this signed margin prices only complete complementary pair groups")
    rewards = recover(ring.sites, [(p,6) for p in first], [(p,6) for p in last], (raw,unary))
    pairs, _, generators = matching_cycles(ring.sites,first,last)
    starts = [min(v for i,p in enumerate(pairs) if g >> i & 1 for v in p) for g in generators]
    lengths = [2*g.bit_count() for g in generators]
    pole, degree = signed_center(rewards.bits, rewards.pairs, gap)
    c = minority_certificate(ring, spacer, lengths, degree, gap)
    return _physical_path(ring, spacer, row_at, first, last, starts, pole, c['roots'], parent_pins, parity_pins)


def frustrated_square_walk(side, hidden, *, distant_radius=1):
    """Square the 8-regular MGG adjacency and add one adverse matching edge per vertex."""
    if type(side) is not int or side < 2 or side % 2 or type(distant_radius) is not int or distant_radius < 0:
        raise ValueError("a positive even side and a nonnegative matching radius are required")
    q = side**2
    if not 0 <= hidden < 1 << q:
        raise ValueError("wrong switching mask")
    base = [Counter() for _ in range(q)]
    for i,j in mgg_edges(side):
        base[i][j] += 1
        base[j][i] += 1
    for i,row in enumerate(base):
        row[i] += 8-sum(row.values())
    square = Counter()
    for i,row in enumerate(base):
        for j,m in row.items():
            for k,n in base[j].items():
                if i < k and m and n:
                    square[i,k] += m*n
    if distant_radius:
        try:
            adverse, _ = distant_matching(q, square.keys(), distant_radius)
        except StopIteration as exc:
            raise ValueError("the chosen square is too small for the requested matching repair") from exc
    else:
        adverse = [(i,i+1) for i in range(0,q,2)]
    pairs = [(i,j,(hidden >> i ^ hidden >> j) & 1,w) for (i,j),w in sorted(square.items())]
    pairs.extend((i,j,1 ^ ((hidden >> i ^ hidden >> j) & 1),1) for i,j in adverse)
    return tuple(pairs)
