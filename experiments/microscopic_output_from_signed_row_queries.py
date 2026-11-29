"""Joint output amplitudes and a polynomial-size query preparation on disjoint native clauses."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native


def signs(mask, word):
    return (-1)**((mask & word).bit_count())


def private_fields(private, decorated):
    """The three conditional false-literal costs, in the private names at anchor zero."""
    fields = []
    previous = 0
    stride = 3+int(decorated)
    for i in range(3):
        path = (private >> (stride*i)) & 1
        gate = (private >> (stride*i+1)) & 1
        helper = (private >> (stride*i+2)) & 1
        fields.append((previous ^ path)+int(gate == helper == 0))
        previous = path
    return tuple(fields)


def anchor_flip(decorated):
    stride = 3+int(decorated)
    return sum((1+8*int(decorated)) << (stride*i) for i in range(3))


def physical_word(raw, private, anchor, decorated):
    """Restore all raw, path, auxiliary, decoration and pad names at the shared anchor."""
    if not raw or len(raw) != len(private) or anchor not in (0,1):
        raise ValueError("expected nonempty matching block lists and one anchor bit")
    n = len(raw)
    width = 10+3*int(decorated)
    if any(not 0 <= y < 8 for y in raw) or any(not 0 <= z < 1 << width for z in private):
        raise ValueError("a report lies outside its physical block")
    raw_word = sum(x << (3*i) for i,x in enumerate(raw))
    flip = anchor_flip(decorated) if anchor else 0
    others = sum((z ^ flip) << (3*n+1+width*i) for i,z in enumerate(private))
    return raw_word | (anchor << (3*n)) | others


class WalshPacket:
    def __init__(self, heights):
        self.heights = tuple(tuple(h) for h in heights)
        if not self.heights or any(len(h) != 8 or min(h) < 0 for h in self.heights):
            raise ValueError("each private value needs eight nonnegative integer amplitudes")
        if len(self.heights) & (len(self.heights)-1):
            raise ValueError("private labels must fill a binary register")
        self.weights = tuple(tuple(v*v for v in row) for row in self.heights)
        self.raw_weights = tuple(map(sum,zip(*self.weights)))
        self.total = sum(self.raw_weights)
        if not self.total:
            raise ValueError("the joint table is empty")
        characters = [[signs(m,y) for y in range(8)] for m in range(8)]
        self.coefficients = tuple(tuple(sum(v*c for v,c in zip(row,ch)) for ch in characters)
                                  for row in self.heights)
        self.zero = sum(row[0]**2 for row in self.coefficients)
        self.nonzero = 8*self.total-self.zero
        self.rate = F(self.nonzero,8*self.total)

    @cache
    def local_tree(self, marked):
        """Squared branch weights for the conditional preparation of (private label, mask)."""
        leaves = tuple(c*c if bool(m) == marked else 0
                       for row in self.coefficients for m,c in enumerate(row))
        levels = [leaves]
        while len(levels[-1]) > 1:
            last = levels[-1]
            levels.append(tuple(last[i]+last[i+1] for i in range(0,len(last),2)))
        return tuple(reversed(levels))

    def raw_packet(self, precision):
        if type(precision) is not int or precision < 1:
            raise ValueError("supply positive dyadic square-root precision")
        return WalshPacket((tuple(isqrt(w << (2*precision)) for w in self.raw_weights),))


@cache
def native_packet(decorated):
    anchor, last, blocks = print_native([(1,2,3)],decorated)
    masks = literal_masks(blocks[0])
    energies = [tuple(loss(masks,(z << anchor) | y) for y in range(8))
                for z in range(1 << (last-anchor))]
    maximum = max(map(max,energies))
    # At t=2^-256, cleared square-root weights are integral on the literal microscopic table.
    return WalshPacket(tuple(tuple(1 << (128*(maximum-v)) for v in row) for row in energies))


def summarized_weights(packet, summary):
    groups = defaultdict(lambda:[0]*8)
    for z, row in enumerate(packet.weights):
        merged = groups[summary(z)]
        for y,w in enumerate(row):
            merged[y] += w
    return dict(groups)


def degree_interval(rows, precision=64):
    """Certified occupied-row mass for exact integer joint probabilities up to one scale."""
    weight = lower_sum = upper_sum = 0
    for row in rows:
        lows = [isqrt(w << (2*precision)) for w in row]
        highs = [v+int(v*v != w << (2*precision)) for v,w in zip(lows,row)]
        lower_sum += sum(lows)**2
        upper_sum += sum(highs)**2
        weight += sum(row)
    normalizer = (8*weight) << (2*precision)
    return 1-F(upper_sum,normalizer), 1-F(lower_sum,normalizer)


class ProjectedRows:
    """Coherent rotations, phases, indexed query schedule and reference output score."""

    def __init__(self, packet, count, queries):
        if type(count) is not int or count < 1 or type(queries) is not int or not 0 <= queries <= count:
            raise ValueError("the whole-row query cap must be between zero and the number of rows")
        self.packet = packet
        self.count = count
        self.queries = queries
        self.common = gcd(packet.zero,packet.nonzero)
        self.zero = packet.zero//self.common
        self.occupied = packet.nonzero//self.common
        self.suffix = [[1]*(queries+1)]
        for _ in range(count):
            row = self.suffix[-1]
            self.suffix.append([self.zero*w+(self.occupied*row[h-1] if h else 0)
                                for h,w in enumerate(row)])
        self.norm = self.common**count*self.suffix[count][queries]
        self.retained = F(self.norm,(8*packet.total)**count)

    def branch_weights(self, remaining, budget):
        """Integer squared weights for taking the next mask zero or nonzero."""
        if not 1 <= remaining <= self.count or not 0 <= budget <= self.queries:
            raise ValueError("invalid counter state")
        row = self.suffix[remaining-1]
        return self.zero*row[budget], self.occupied*row[budget-1] if budget else 0

    def query_schedule(self, masks):
        if len(masks) != self.count or any(not 0 <= m < 8 for m in masks):
            raise ValueError("supply one three-bit mask per row")
        active = [(i,m) for i,m in enumerate(masks) if m]
        if len(active) > self.queries:
            raise ValueError("the label exceeds the prepared query cap")
        return tuple(active+[(0,0)]*(self.queries-len(active)))

    def probability(self, raw, private, forbidden):
        """Offline score of the canonical joint readout, given the actual signed rows."""
        if len(raw) != self.count or len(private) != self.count or len(forbidden) != self.count:
            raise ValueError("the three arrays must cover every row")
        polynomial = [1]+[0]*self.queries
        for x,z,w in zip(raw,private,forbidden):
            if not 0 <= x < 8 or not 0 <= w < 8 or not 0 <= z < len(self.packet.heights):
                raise ValueError("invalid signed block")
            row = self.packet.coefficients[z]
            marked = sum(signs(m,x ^ w)*row[m] for m in range(1,8))
            polynomial = [row[0]*v+(marked*polynomial[h-1] if h else 0)
                          for h,v in enumerate(polynomial)]
        return F(sum(polynomial)**2,8**self.count*self.norm)
