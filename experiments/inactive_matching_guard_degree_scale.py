"""Absorb thermal unary fields and compile old signed clauses at the square inverse-activity scale."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, lcm, prod

from alternating_cycle_distance_for_dense_gibbs_checks import is_matching
from binary_guard_marginal_on_reordered_matching_covers import GuardFiber
from reprinting_ordinary_loss_at_binary_rank import proper_rows
from sampling_mostly_inactive_binary_matching_guards import MostlyInactiveGuard
from sampling_the_full_weighted_guard_cover import Elimination, NativeGuard, Table, bit_index


@lru_cache(maxsize=16)
def inactive_table(beta):
    if type(beta) is not int or beta < 128:
        raise ValueError("the uniform low-temperature theorem uses integer beta >=128")
    native = NativeGuard(((1,2,3),), 3, beta)
    ext = native.local[0][1]
    table, = [t for t in native.tables if t.sites == ext]
    return tuple(table.weights[2*x] for x in range(8))


@dataclass(frozen=True)
class Residual:
    sites: tuple
    blocks: tuple
    cutoff_size: int
    cutoffs: tuple

    def cutoff(self, word):
        return self.cutoffs[bit_index(self.sites, word)]


def absorbed_table(table, beta):
    unary = [(table[0],table[1 << i]) for i in range(3)]
    ratios = [Fraction(w, prod(unary[i][(x >> i)&1] for i in range(3)))
              for x,w in enumerate(table)]
    floor = min(ratios)
    inverse_excess = 1 << (2*beta-5)
    marks = [(v/floor-1)*inverse_excess for v in ratios]
    if min(marks) < 0 or max(marks) > 1:
        raise ArithmeticError("unary-removed native table exceeds its quadratic envelope")
    size = lcm(*(v.denominator for v in marks))
    return unary, floor, size, tuple(int(v*size) for v in marks)


class AdjustedZeroGuard(MostlyInactiveGuard):
    """The previous exact past sampler with the actual three single-occurrence fields absorbed."""

    def __init__(self, rows, n, beta=256):
        table = inactive_table(beta)
        unary, floor, size, thresholds = absorbed_table(table, beta)
        self.native = native = NativeGuard(rows, n, beta)
        self.fiber = fiber = GuardFiber(native, 0)
        self.blocks = tuple((v,) for v in range(1,n+1))
        self.mark_denominator = (1 << (2*beta-5))+1
        self.active_cross = []
        self.cross = []
        self.incident = [[] for _ in self.blocks]
        local = [[] for _ in self.blocks]
        owners = {v-1:i for i in range(n) for v in native.parent.copies[i+1]}
        self.orders = [tuple(v-1 for v in native.parent.copies[i+1]) for i in range(n)]
        removed = set()
        for j, (_, external, _) in enumerate(native.local):
            _, *ports = external
            outer = tuple(ports)
            groups = tuple(owners[v] for v in ports)
            row = native.parent.original[j]
            signs = sum((x < 0) << i for i,x in enumerate(row))
            if groups != tuple(abs(x)-1 for x in row):
                raise ArithmeticError("an old occurrence left its named native lane")
            f = Residual(outer, groups, size, tuple(thresholds[x ^ signs] for x in range(8)))
            removed.add(outer)
            self.cross.append(f)
            for i,(site,group) in enumerate(zip(ports,groups,strict=True)):
                field = unary[i] if row[i] > 0 else unary[i][::-1]
                local[group].append(Table((site,),field))
                self.incident[group].append(f)
        self.constant = floor**len(self.cross)
        for tab in fiber.tables:
            if tab.sites in removed:
                continue
            if not tab.sites:
                self.constant *= tab.weights[0]
            else:
                lane, = {owners[v] for v in tab.sites}
                local[lane].append(tab)
        degree = max(map(len,self.incident))
        if 3*degree >= self.mark_denominator:
            raise ValueError("the measured residual degree exceeds the certified past bound")
        self.offspring_bound = Fraction(2*degree,self.mark_denominator-degree)
        self.base = [Elimination(tabs,order) for tabs,order in zip(local,self.orders,strict=True)]

    def independent_mass(self):
        return self.constant * prod(p.integer_lower for p in self.base)


def orbit_ratio(table, mask):
    even = prod(w for x,w in enumerate(table) if (x & mask).bit_count() % 2 == 0)
    odd = prod(w for x,w in enumerate(table) if (x & mask).bit_count() % 2 == 1)
    return Fraction(odd,even)


def log_two_lower(beta):
    """Rational atanh series. Multiplication by beta leaves less than 1/16 error."""
    terms = beta.bit_length()+2
    return 2*sum(Fraction(1,(2*i+1)*3**(2*i+1)) for i in range(terms))


def original_gate_word(decoder, matching, old_names):
    """Read the original SAT bits at their native variable-gate copies in a full matching."""
    if not 0 <= old_names <= decoder.parent.variables:
        raise ValueError("original names must be a prefix of the compiled names")
    graph = decoder.repairs.graph
    if not is_matching(graph, matching):
        raise ValueError("expected a perfect matching of the compiled print")
    raw = decoder.repairs.printed.decode(graph.old_word(matching))
    return bit_index(tuple(decoder.parent.copies[v][0]-1 for v in range(1,old_names+1)), raw)


@dataclass(frozen=True)
class OrbitPacket:
    names: tuple
    mask: int
    preferred_parity: int
    repeats: int

    def row_types(self):
        for signs in range(8):
            # The odd truth sector has greater weight. A translation of parity
            # 1-preferred moves the larger entry to the requested old parity.
            copies = 1+self.repeats*int((signs & self.mask).bit_count() % 2 == 1-self.preferred_parity)
            yield tuple(-v if (signs >> i)&1 else v for i,v in enumerate(self.names)), copies


class InactiveLossCompiler:
    """Exact integer descriptions of repeated proper rows in the actual all-zero guard print."""

    strength = 1024

    def __init__(self, rows, n=None, beta=256):
        self.original, self.old_names = proper_rows(rows,n)
        if not self.original or {abs(v) for row in self.original for v in row} != set(range(1,self.old_names+1)):
            raise ValueError("expected a nonempty proper source with consecutive used old names")
        self.beta = beta
        self.table = inactive_table(beta)
        self.ratios = {mask:orbit_ratio(self.table, mask) for mask in (1,3)}
        if min(self.ratios.values()) <= 1:
            raise ArithmeticError("the signed native orbit lost its preferred parity")
        self.logical = self.old_names+len(self.original)
        self.names = self.logical
        self.packets = []
        for j,row in enumerate(self.original):
            (a,b,c) = (abs(x) for x in row)
            u,v,w = (1 if x > 0 else -1 for x in row)
            z = self.old_names+j+1
            for names, coefficient in (((a,),-u), ((b,),-v), ((c,),w), ((z,),-3),
                                       ((a,b),u*v), ((a,z),2*u), ((b,z),2*v), ((c,z),-w)):
                # exp(-strength*coefficient*spin) gives larger mass to odd parity
                # when the coefficient is positive.
                self._packet(names, int(coefficient > 0), 2*self.strength*abs(coefficient))
        # A gate fixed zero intrinsically favors raw zero. Cancel that cost for
        # logical and auxiliary names. Filler names contribute only common sums.
        gate_price = (beta-1)*log_two_lower(beta)
        for v in range(1,self.logical+1):
            self._packet((v,), 1, gate_price)

    def _packet(self, names, preferred, contrast):
        mask = (1 << len(names))-1
        repeats = ceil(contrast/(self.ratios[mask]-1))
        extra = 3-len(names)
        full = tuple(names)+tuple(range(self.names+1,self.names+extra+1))
        self.names += extra
        self.packets.append(OrbitPacket(full,mask,preferred,repeats))

    def row_counts(self):
        counts = Counter()
        for packet in self.packets:
            for row,k in packet.row_types():
                counts[row] += k
        return counts

    def degrees(self):
        out = Counter()
        for packet in self.packets:
            for v in packet.names:
                out[v] += 8+4*packet.repeats
        return out

    def printed_rows(self):
        """Stream the complete physical input; its fixed temperature-dependent constant is large."""
        for packet in self.packets:
            for row,k in packet.row_types():
                for _ in range(k):
                    yield row

    def auxiliary_word(self, old):
        if type(old) is not int or not 0 <= old < 1 << self.old_names:
            raise ValueError("expected an assignment of the old source")
        new = old
        for j,row in enumerate(self.original):
            a,b = (int(bool((old >> (abs(v)-1)) & 1) != (v > 0)) for v in row[:2])
            new |= (a*b) << (self.old_names+j)
        return new
