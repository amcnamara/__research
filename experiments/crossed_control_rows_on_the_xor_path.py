"""Index every original physical row of a buffered layout realizing signed pair scores."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


CONTROLS = 24*21
GAIN = F(2, 21325)


def prefix_index(limit, value, prefix):
    """Largest index below limit whose nondecreasing prefix is at most value, at arbitrary bit length."""
    lo, hi = 0, limit
    while hi-lo > 1:
        mid = (lo+hi)//2
        if prefix(mid) <= value:
            lo = mid
        else:
            hi = mid
    return lo


@dataclass(frozen=True)
class Segment:
    kind: str
    first: int
    second: int
    work_before: int
    work_count: int


class WorkPermutation:
    """Number original work rows by (control, repeat), then equality rows, then one probe."""
    def __init__(self, sites, controls, extra, repeats, equalities, pairs, unary, *, rounds=1):
        self.sites, self.controls = sites, controls
        self.repeats, self.equalities = repeats, equalities
        if type(rounds) is not int or rounds < 1:
            raise ValueError("a positive number of complete crossing rounds is required")
        self.rounds = rounds
        self.work = (sites*controls+extra)*repeats
        self.total = self.work+equalities+1
        self.demand = self.total-2
        if min(sites, controls, repeats) < 1 or extra < 0 or equalities < self.work+2:
            raise ValueError("expect positive work inventory and enough original equality buffers")
        self.segments, self.ends = [], []
        self.changed, self.rest = {}, {}
        def add(kind, i, j, count):
            before = self.ends[-1] if self.ends else 0
            self.segments.append(Segment(kind, i, j, before, count))
            self.ends.append(before+count)
            return self.segments[-1]
        for a, b in pairs:
            if (a == b or min(a, b) < 0 or max(a, b) >= sites or a in self.changed or b in self.changed
                    or repeats < rounds*controls):
                raise ValueError("a crossed pair needs two fresh sites and enough repeats for every round")
            seg = add('pair', a, b, 2*rounds*controls**2)
            self.changed[a] = self.changed[b] = seg
        for a in unary:
            if a not in range(sites) or a in self.changed or repeats < 2*rounds:
                raise ValueError("a unary change needs a fresh site and two repeats in each round")
            self.changed[a] = add('unary', a, -1, 2*rounds*controls)
        for a in range(sites+1):
            seg = self.changed.get(a)
            used = 0 if seg is None else rounds*(controls if seg.kind == 'pair' else 2)
            count = (extra if a == sites else controls)*(repeats-used)
            if count:
                self.rest[a] = add('rest', a, used, count)
        assert self.ends[-1] == self.work

    def original(self, position, crossed=True):
        """The original labeled occurrence at a position in the permuted physical word."""
        if position not in range(self.total):
            raise IndexError("physical row position out of range")
        if position >= 2*self.work:
            if position == self.demand:
                return self.total-1
            return position-1 if position == self.total-1 else position
        seg = self.segments[bisect_right(self.ends, position//2)]
        j = position-2*seg.work_before
        c, a = self.controls, self.repeats
        if seg.kind == 'rest':
            i, buffer = divmod(j, 2)
            if buffer:
                return self.work+seg.work_before+i
            offset, local = divmod(i, a-seg.second)
            return (seg.first*c+offset)*a + seg.second+local
        block, place = divmod(j, 4)
        if not crossed:
            place = (0, 2, 1, 3)[place]
        if place >= 2:
            return self.work+seg.work_before+2*block+place-2
        if seg.kind == 'unary':
            turn, control = divmod(block, c)
            return (seg.first*c+control)*a+2*turn+place
        turn, cross = divmod(block, c*c)
        i, k = divmod(cross, c)
        return (seg.first*c+i)*a+turn*c+k if place == 0 else (seg.second*c+k)*a+turn*c+i

    def position(self, original, crossed=True):
        """Inverse on original row occurrences, including duplicate equalities and repeats."""
        if original not in range(self.total):
            raise IndexError("original row index out of range")
        if original >= 2*self.work:
            if original == self.total-1:
                return self.demand
            return original+1 if original == self.total-2 else original
        if original >= self.work:
            slot = original-self.work
            seg = self.segments[bisect_right(self.ends, slot)]
            j = slot-seg.work_before
            if seg.kind == 'rest':
                return 2*seg.work_before+2*j+1
            block, index = divmod(j, 2)
            place = index+2
        else:
            control, repeat = divmod(original, self.repeats)
            site = min(control//self.controls, self.sites)
            local = control-site*self.controls
            seg = self.changed.get(site)
            limit = 0 if seg is None else self.rounds*(self.controls if seg.kind == 'pair' else 2)
            if repeat >= limit:
                seg = self.rest[site]
                rank = local*(self.repeats-limit)+repeat-limit
                return 2*seg.work_before+2*rank
            if seg.kind == 'unary':
                turn, place = divmod(repeat, 2)
                block = turn*self.controls+local
            else:
                turn, other = divmod(repeat, self.controls)
                place = int(site != seg.first)
                i, k = (other, local) if place else (local, other)
                block = (turn*self.controls+i)*self.controls+k
        if not crossed:
            place = (0, 2, 1, 3)[place]
        return 2*seg.work_before+4*block+place


class PrintedXorRing:
    """Original unsigned 24-copy compiler, with its native rows available by index."""
    def __init__(self, sites, repeats, coupling):
        if min(sites, repeats, coupling) < 1:
            raise ValueError("positive path length, repetition and equality coupling required")
        self.sites, self.repeats, self.coupling = sites, repeats, coupling
        self.raw = 25*sites+1
        self.side = 1+isqrt(self.raw+96*sites-1)
        self.selectors = self.side**2
        self.extra = sites+1+self.selectors
        self.work = (sites*CONTROLS+self.extra)*repeats
        self.edge_count = 4*self.side*(self.side-1)
        self.equalities = 2*self.edge_count*repeats*coupling
        self.total = self.work+self.equalities+1

    def edge(self, number):
        """Index the four standard Margulis generators in vertex order, omitting loops."""
        side = self.side
        if number not in range(self.edge_count):
            raise IndexError("unknown selector edge")
        def horizontal(x):
            return 2*x-int(x > 0)-int(x > side//2)
        def rows(x):
            return x*horizontal(side)+side*horizontal(x)
        i = prefix_index(side, number, rows)
        local = number-rows(i)
        vertical = horizontal(i+1)-horizontal(i)
        def columns(x):
            return horizontal(x)+x*vertical
        j = prefix_index(side, local, columns)
        candidates = (((i+2*j) % side, j), ((i+2*j+1) % side, j),
                      (i, (j+2*i) % side), (i, (j+2*i+1) % side))
        proper = [u*side+v for u, v in candidates if (u, v) != (i, j)]
        return i*side+j, proper[local-columns(j)]

    def selector(self, i):
        return self.raw+1+i

    def row(self, original):
        if original not in range(self.total):
            raise IndexError("unknown physical row")
        if original == self.total-1:
            return (self.selector(self.selectors-1),)
        if original >= self.work:
            unit = (original-self.work)//self.repeats
            edge = unit//(2*self.coupling)
            v, w = self.edge(edge)
            if unit % 2:
                v, w = w, v
            return (-self.selector(v), self.selector(w))
        control = original//self.repeats
        if control >= self.sites*CONTROLS:
            i = control-self.sites*CONTROLS
            if i <= self.sites:
                return (self.selector(i), -(i+1))
            i -= self.sites+1
            reward = self.raw+self.selectors+96*self.sites+i+1
            return (self.selector(i), -reward)
        copy, slot = divmod(control, 21)
        site = copy//24
        output = self.sites+2+copy
        if slot == 0:
            return (self.selector(output-1), -output)
        setting, line = divmod(slot-1, 5)
        left, right = divmod(setting, 2)
        j = 4*copy+setting
        t = self.selector(self.raw+j)
        gate = self.raw+self.selectors+j+1
        if line == 4:
            return (-gate, -(site+1) if left else site+1, -(site+2) if right else site+2)
        selector, mismatch = divmod(line, 2)
        forbidden = selector, left ^ right ^ mismatch, 1-(selector & mismatch)
        return tuple(-v if bit else v for v, bit in zip((t, output, gate), forbidden))

    def layout(self, pairs, unary, *, rounds=1):
        return WorkPermutation(self.sites, CONTROLS, self.extra, self.repeats, self.equalities,
                               pairs, unary, rounds=rounds)


def chart_remainder(repeats, coupling, spacer):
    """Upper bound per path site on pairwise differences of errors beyond switched spacers."""
    if coupling < 15 or coupling % 5 or spacer < 1:
        raise ValueError("use a positive spacer and a certified equality strength divisible by five")
    theta = F(3, 1024**(spacer+1)-1)
    xi = F(1, 2**(96*(2*coupling//5-5)))
    zeta = 1204*xi+(8072*repeats+max(2016*repeats, (32*coupling+1010)*repeats+2))*theta
    total = 144*xi+(144*repeats*(7+8*coupling)+1)*theta
    return theta, zeta, 144*xi+12*zeta*total
