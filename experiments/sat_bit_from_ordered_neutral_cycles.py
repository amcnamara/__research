"""Print a uniform family of neutral matching cycles and the physical row order for a SAT switch."""

import argparse
import json
import sys
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cached_property
from itertools import product
from math import ceil

from crossed_control_rows_on_the_xor_path import CONTROLS, GAIN, PrintedXorRing, chart_remainder, prefix_index


def opposite_edge(left, right):
    """A signed cut rewards opposite truth values of the two signed literals."""
    return abs(left), abs(right), 1 ^ int(left < 0) ^ int(right < 0)


class GuardedCut:
    def __init__(self, clauses, alpha, degree):
        alpha = F(alpha)
        if not clauses or any(len(row) != 3 or any(type(l) is not int or not l for l in row) for row in clauses):
            raise ValueError("a nonempty ternary source with nonzero signed names is required")
        counts = Counter(abs(l) for row in clauses for l in row)
        if not 0 < alpha <= 1 or (alpha*len(clauses)).denominator != 1 or degree < max(counts.values()):
            raise ValueError("require a positive integral calibration and a sufficient occurrence bound")
        self.source_names = sorted(counts)
        m = len(clauses)
        self.m, self.degree = m, degree
        self.bonus = int(alpha*m)
        self.switch, self.anchor = 1, 2
        self.variables = 6*m+2
        old = {name: 3+i for i, name in enumerate(self.source_names)}
        self.clauses = [tuple(old[abs(l)]*(1 if l > 0 else -1) for l in row) for row in clauses]
        self.edges = []
        self.triangles = []
        self.helpers = []
        for j, (a, b, c) in enumerate(self.clauses):
            helper = 3+3*m+j
            p, q = 3+4*m+2*j, 4+4*m+2*j
            self.helpers.append((helper, p, q))
            for i, k, l, t in ((-self.switch, a, helper, p), (-helper, b, c, q)):
                for triangle in ((i, k, t), (-t, l, self.anchor)):
                    self.triangles.append(triangle)
                    for x, y in zip(triangle, triangle[1:]+triangle[:1]):
                        self.edges.append(opposite_edge(x, y))
        self.edges.extend([(self.switch, self.anchor, 1)]*self.bonus)

    def score(self, bits):
        return sum((bits[i] ^ bits[j]) == target for i, j, target in self.edges)

    def completion(self, old_values, switch, anchor):
        """Optimize the private choices independently at a supplied old word and relative switch."""
        if len(old_values) != len(self.source_names) or any(b not in (0, 1) for b in (*old_values, switch, anchor)):
            raise ValueError("expected one Boolean value per original variable and the two control bits")
        bits = [0]*(self.variables+1)
        bits[self.switch] = switch
        bits[3:3+len(old_values)] = old_values
        for j, (d, p, q) in enumerate(self.helpers):
            edges = self.edges[12*j:12*j+12]
            best = -1
            for candidate in product((0, 1), repeat=3):
                bits[d], bits[p], bits[q] = candidate
                score = sum((bits[i] ^ bits[k]) == t for i, k, t in edges)
                if score > best:
                    best, selected = score, candidate
            bits[d], bits[p], bits[q] = selected
        return tuple(x ^ anchor for x in bits)


class NeutralCutCycles:
    """Fixed physical slots depend only on m, degree, calibration and replication."""
    def __init__(self, cut, replication=None):
        m, d, bonus = cut.m, cut.degree, cut.bonus
        r = m if replication is None else replication
        if type(r) is not int or r < 1:
            raise ValueError("replication must be a positive integer")
        sizes = (0, (2*m+bonus)*r+3, (5*m+bonus)*r+3,
                 *([2*d*r+3]*(3*m)), *([4*r+3]*(3*m)))
        self._allocate(cut, r, sizes, [(cut.anchor, m)])

    def _allocate(self, cut, r, sizes, zero_rewards, *, edge_multiplicities=None):
        """Allocate complementary occurrence rails and then unary rewards for named zero bits."""
        self.cut, self.replication = cut, r
        # Slot zero of each cycle stays free of rewards, including the reported first parity.
        self.sizes = sizes
        self.start = [0]
        cursor = 0
        for size in self.sizes[1:]:
            self.start.append(cursor)
            cursor += 2*size
        self.width = cursor
        self.term_ports = []
        self.term_offsets = [0]
        if edge_multiplicities is None:
            edge_multiplicities = [1]*len(cut.edges)
        if len(edge_multiplicities) != len(cut.edges):
            raise ValueError("each signed edge needs one multiplicity")
        slot = [1]*len(self.sizes)
        def allocate(v, count):
            j = slot[v]
            slot[v] += count
            if slot[v] > self.sizes[v]:
                raise ValueError("the fixed cycle has too few reserved ports")
            return self.start[v]+2*j
        for (i, j, t), weight in zip(cut.edges, edge_multiplicities):
            if type(weight) is not int or weight < 1:
                raise ValueError("edge multiplicities must be positive integers")
            count = r*weight
            self.term_ports.append((allocate(i, count), allocate(j, count) ^ t))
            self.term_offsets.append(self.term_offsets[-1]+count)
        self.coupled_intervals = [(self.start[v]+2, self.start[v]+2*slot[v])
                                  for v in range(1, len(self.sizes)) if slot[v] > 1]
        self.unary_ranges = [(allocate(v, count*r)^1, count*r) for v, count in zero_rewards]
        self.first_unary = self.unary_ranges[0][0] if self.unary_ranges else None

    @cached_property
    def pairs(self):
        return [(a+2*i ^ mate, b+2*i ^ mate)
                for (a, b), lo, hi in zip(self.term_ports, self.term_offsets, self.term_offsets[1:])
                for i in range(hi-lo) for mate in (0, 1)]

    @cached_property
    def unary(self):
        return [start+2*i for start, count in self.unary_ranges for i in range(count)]

    @cached_property
    def layers(self):
        first, middle, last = [], [], []
        for v in range(1, len(self.sizes)):
            r, base = self.sizes[v], self.start[v]
            for j in range(r):
                a = base+2*j
                first.append(((a, a+1), 6))
                last.append(((a+1, base+(2*j+2)%(2*r)), 14))
                if j:
                    middle.append(((a, base+(2*j+3)%(2*r)), 14))
            following = 1 if v == self.cut.variables else v+1
            middle.append(((base+3, self.start[following]), 15))
        return first, middle, last

    def word(self, bits):
        return tuple(b for v in range(1, len(self.sizes)) for _ in range(self.sizes[v])
                     for b in (bits[v], 1-bits[v]))

    def fixed_physical_order(self):
        """Move all formula dependence into the last matching for the two-round version."""
        rename = {0: 0, 1: 1}
        cursor = 2
        pairs, unary = [], []
        for k in range(0, len(self.pairs), 2):
            a, b = self.pairs[k]
            assert self.pairs[k+1] == (a^1, b^1)
            rename.update({a: cursor, a^1: cursor+1, b: cursor+2, b^1: cursor+3})
            pairs.extend(((cursor, cursor+2), (cursor+1, cursor+3)))
            cursor += 4
        for a in self.unary:
            rename.update({a: cursor, a^1: cursor+1})
            unary.append(cursor)
            cursor += 2
        for a in range(0, self.width, 2):
            if a not in rename:
                rename.update({a: cursor, a^1: cursor+1})
                cursor += 2
        assert cursor == self.width
        last = [((rename[a], rename[b]), table) for (a, b), table in self.layers[2]]
        return rename, pairs, unary, last


class SiteRuns:
    """Count physical sites before an index in disjoint equal-stride runs."""
    def __init__(self, runs, stride):
        self.stride = stride
        self.start, self.before, self.count = [], [], []
        self.total = 0
        for start, count in runs:
            if count <= 0 or self.start and start <= self.start[-1]+stride*(self.count[-1]-1):
                raise ValueError("site runs must be nonempty, ordered and disjoint")
            self.start.append(start)
            self.count.append(count)
            self.before.append(self.total)
            self.total += count

    def prefix(self, n):
        j = bisect_right(self.start, n-1)-1
        if j < 0:
            return 0
        return self.before[j]+min(self.count[j], (n-1-self.start[j])//self.stride+1)

    def at(self, index):
        if index not in range(self.total):
            raise IndexError("site index outside the runs")
        j = bisect_right(self.before, index)-1
        return self.start[j]+self.stride*(index-self.before[j])


class RepeatedCutOrder:
    """Index the exponentially large fixed constants without listing identical term replicas."""
    def __init__(self, code, ring, fixed_body=False, *, rounds=1, unary_stride=2):
        self.code, self.ring, self.fixed_body = code, ring, fixed_body
        self.rounds = rounds
        if (type(rounds) is not int or rounds < 1 or ring.sites != code.width
                or ring.repeats < rounds*CONTROLS or ring.equalities < ring.work+2):
            raise ValueError("the physical repeat inventory does not support all crosses")
        self.coupled = 4*code.term_offsets[-1]
        self.unaries = sum(count for _, count in code.unary_ranges)
        if fixed_body:
            paired = [(2, self.coupled)] if self.coupled else []
            unary = [(2+self.coupled, self.unaries)] if self.unaries else []
        else:
            paired = [(lo, hi-lo) for lo, hi in code.coupled_intervals]
            unary = code.unary_ranges
        self.paired = SiteRuns(paired, 1)
        if unary_stride not in (1, 2):
            raise ValueError("unary runs use consecutive sites or alternating rails")
        self.unary = SiteRuns(unary, unary_stride)
        self.pair_work = rounds*CONTROLS**2*self.coupled
        self.cross_work = self.pair_work+2*rounds*CONTROLS*self.unaries
        self.remaining = self.prefix(code.width)

    def prefix(self, n):
        """Remaining ordinary work at physical sites strictly before n."""
        used = self.rounds*(CONTROLS*self.paired.prefix(n)+2*self.unary.prefix(n))
        return CONTROLS*(self.ring.repeats*n-used)

    def original(self, position):
        ring, code, c = self.ring, self.code, CONTROLS
        if position not in range(ring.total):
            raise IndexError("unknown physical row")
        if position >= 2*ring.work:
            if position == ring.total-2:
                return ring.total-1
            return position-1 if position == ring.total-1 else position
        if position < 2*self.cross_work:
            block, place = divmod(position, 4)
            if place >= 2:
                return ring.work+2*block+place-2
            if position < 2*self.pair_work:
                pair, within = divmod(block, self.rounds*c*c)
                turn, cross = divmod(within, c*c)
                repetition, mate = divmod(pair, 2)
                if self.fixed_body:
                    a = 2+4*repetition
                    b = a+2
                else:
                    term = bisect_right(code.term_offsets, repetition)-1
                    j = repetition-code.term_offsets[term]
                    a, b = (v+2*j for v in code.term_ports[term])
                i, k = divmod(cross, c)
                if place == 0:
                    return ((a^mate)*c+i)*ring.repeats+turn*c+k
                return ((b^mate)*c+k)*ring.repeats+turn*c+i
            j, within = divmod(block-self.pair_work//2, self.rounds*c)
            turn, i = divmod(within, c)
            return (self.unary.at(j)*c+i)*ring.repeats+2*turn+place
        j, buffer = divmod(position, 2)
        if buffer:
            return ring.work+j
        slot = j-self.cross_work
        if slot >= self.remaining:
            return code.width*c*ring.repeats+slot-self.remaining
        site = prefix_index(code.width, slot, self.prefix)
        before = self.prefix(site)
        per_control = (self.prefix(site+1)-before)//c
        control, t = divmod(slot-before, per_control)
        return (site*c+control)*ring.repeats+ring.repeats-per_control+t


def certified_replication(m, degree, alpha, repeat, coupling, spacer):
    """A sufficient replication for the stated finite, chartwise odds bound."""
    alpha = F(alpha)
    if repeat < CONTROLS or (2559**repeat << 96) > 2560**repeat:
        raise ValueError("the work repetition must give lambda at most 2^-96")
    theta, zeta, error = chart_remainder(repeat, coupling, spacer)
    if zeta > F(1, 16) or (100+12*degree)*error > GAIN*theta*alpha/32:
        raise ValueError("choose a stronger fixed physical layout for this source-gap certificate")
    return m*ceil(128/(GAIN*theta*alpha))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alpha', default='1/16')
    parser.add_argument('--degree', type=int, required=True)
    parser.add_argument('--replication', type=int)
    parser.add_argument('--repeat', type=int, default=200000)
    parser.add_argument('--coupling', type=int, default=190)
    parser.add_argument('--spacer', type=int, default=190)
    parser.add_argument('--certified', action='store_true', help='use the explicit all-size replication')
    parser.add_argument('--two-opposed', action='store_true')
    parser.add_argument('--row', type=int, action='append', default=[])
    parser.add_argument('--fixed-body', action='store_true')
    parser.add_argument('--matchings', action='store_true')
    args = parser.parse_args()
    cut = GuardedCut(json.load(sys.stdin), F(args.alpha), args.degree)
    replication = args.replication
    if args.certified:
        if replication is not None:
            parser.error("choose an explicit replication or the certified one")
        replication = certified_replication(cut.m, cut.degree, F(args.alpha), args.repeat, args.coupling, args.spacer)
    code = NeutralCutCycles(cut, replication)
    ring = PrintedXorRing(code.width, args.repeat, args.coupling)
    order = RepeatedCutOrder(code, ring, args.fixed_body)
    record = dict(path_sites=code.width, cycle_bits=cut.variables, private_rows=ring.total,
                  demand_after=ring.total-2, spacer=args.spacer, rows=[(j, ring.row(order.original(j))) for j in args.row])
    if args.matchings:
        if args.fixed_body:
            _, _, _, last = code.fixed_physical_order()
            layers = code.layers[0], last
        else:
            layers = code.layers
        if args.two_opposed:
            layers = layers[0], [(pair, 6) for pair, _ in layers[-1]]
        record['matchings'] = layers
    print(json.dumps(record))


if __name__ == "__main__":
    main()
