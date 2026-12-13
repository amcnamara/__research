"""Uniform ranks for physical translates of an announced regular syndrome.

The public entry uses the generated order and dense check target. It never
solves for a short word. A real selector is used only by the independent
comparison in the separate checker.
"""

from copy import copy
from fractions import Fraction
from math import comb


def extended_layout(layout, k, distance):
    """Use the supplied lower bound on the dense relative marked distance."""
    out = copy(layout)
    if k < 2 or not 0 < distance <= 1:
        raise ValueError("repetition or distance")
    b = out.c.size
    out.k = k
    out.finish = out.fixed+3*k*len(out.triples)
    half = Fraction(distance)*((k+2*out.c.rep)*b)/2
    out.t = (half.numerator-1)//half.denominator
    out.size = 8*out.t
    if out.size < out.fixed+k*b+2:
        raise ValueError("padding too short")
    return out


def rank_bits(n, w):
    if w < 0 or w > n:
        raise ValueError("weight outside the block")
    return comb(n, w).bit_length()-1


def unrank(n, w, rank):
    """Dyadic lexicographic subset. Yield remaining widths, including current site."""
    count = comb(n, w)
    if rank < 0 or rank.bit_length() >= count.bit_length():
        raise ValueError("rank outside the dyadic prefix")
    while w:
        yes = count*w//n
        if rank < yes:
            yield n
            w -= 1
            count = yes
        else:
            rank -= yes
            count -= yes
        n -= 1


def rate_parameters(b, k, h, aux, size, repeat_rate, helper_rate):
    """Return physical prices and independent rank widths for both regions."""
    if repeat_rate < 0 or helper_rate < 0:
        raise ValueError("negative density")
    r = int(k*repeat_rate)
    c = int(h*helper_rate)
    if 2*r >= k or 8*(b*r+2*aux+c)+(k-2*r)*b > size:
        raise ValueError("the simultaneous weight cap is exceeded")
    return r, c, rank_bits(k, r), rank_bits(h, c)


def physical_syndrome(layout, check_ones):
    """Announce the original right hand side on both copies of the core."""
    out = bytearray(layout.size)
    m = len(layout.c.core)
    for i in check_ones:
        if not 0 <= i < m-len(layout.c.running)-layout.c.base+layout.c.size-1:
            raise ValueError("index outside dense checks")
        out[i] = out[i+m] = 1
    return out


class Packets:
    def __init__(self, layout, check_ones, repeat_rate, helper_rate):
        self.layout = layout
        self.announced = physical_syndrome(layout, check_ones)
        if not any(self.announced):
            raise ValueError("need a nonzero syndrome for the comparison")
        c = layout.c
        self.b = c.size
        self.k = layout.k+2*c.rep
        self.helper = layout.size-self.b*self.k-2*c.aux-layout.groups-2
        self.r, self.c, self.block_bits, self.spare_bits = rate_parameters(
            self.b, self.k, self.helper, c.aux, layout.size, repeat_rate, helper_rate)
        self.bits = self.b*self.block_bits+self.spare_bits
        self.real_bound = (self.k-2*self.r)*(self.b//8)+self.b*self.r+2*c.aux+self.c
        self.idle_weight = self.b*self.r+self.c
        self.where = {}
        end = layout.finish
        for i, group in enumerate(layout.triples):
            for j, pos in enumerate(group):
                self.where[pos] = (layout.fixed+3*layout.k*i+j, 3)
        for pos in layout.omitted:
            self.where[pos] = (end, 1)
            end += layout.k
        self.start_pad = end
        assert end <= layout.size-2 and self.real_bound <= layout.t
        assert self.helper == 4*layout.groups+layout.size-2-end

    def physical_index(self, i, j):
        c = self.layout.c
        if j < 2*c.rep:
            return (j//c.rep)*c.unpadded+i*c.rep+j%c.rep
        start, stride = self.where[i]
        return start+stride*(j-2*c.rep)

    def helper_index(self, j):
        if j < 4*self.layout.groups:
            # Retain three forced taps and just one member of the free pair.
            return 2*self.layout.c.unpadded+(j//4)*5+j%4
        return self.start_pad+j-4*self.layout.groups

    def mask(self, rank):
        if rank < 0 or rank.bit_length() > self.bits:
            raise ValueError("rank outside the packet")
        z = bytearray(self.layout.size)
        for i in range(self.b):
            low = rank & ((1 << self.block_bits)-1)
            rank >>= self.block_bits
            for a in unrank(self.k, self.r, low):
                z[self.physical_index(i, self.k-a)] = 1
        for a in unrank(self.helper, self.c, rank):
            z[self.helper_index(self.helper-a)] = 1
        assert sum(z) == self.idle_weight and z[self.layout.marker] == 0
        return z

    def pair(self, rank):
        mask = self.mask(rank)
        idle = bytearray(mask[a] ^ mask[b] ^ mask[c] for a, b, c in self.layout.rows())
        active = bytearray(i ^ j for i, j in zip(idle, self.announced, strict=True))
        return idle, active
