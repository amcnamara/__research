"""Reprint a proper ternary loss with its original row count and explicit named fibers."""

from collections import Counter
from functools import reduce
from itertools import product
from math import prod
from operator import or_

from affine_orbit_tests_for_native_pair_merges import coordinate_solver, insert
from residual_loss_after_xor_extraction import walsh_eighths
from sampling_separable_native_loss import active_bits


def gather(word, positions):
    return sum(((word >> old) & 1) << i for i,old in enumerate(positions))


def scatter(word, positions):
    return sum(((word >> i) & 1) << old for i,old in enumerate(positions))


def proper_rows(rows, names):
    rows = tuple(tuple(row) for row in rows)
    if any(len(row) != 3 or any(type(x) is not int or not x for x in row)
           or len({abs(x) for x in row}) != 3 for row in rows):
        raise ValueError("three literals on distinct named variables are required per row")
    used_width = max((abs(lit) for row in rows for lit in row),default=0)
    names = used_width if names is None else names
    if type(names) is not int or names < used_width:
        raise ValueError("the declared width must contain every used name")
    return rows,names


def _compact_rows(rows, section, width):
    target_names = {site+1:i+1 for i,site in enumerate(section)}
    result = []
    for row in rows:
        if any(lit < 0 and -lit not in target_names for lit in row):
            continue
        short = tuple(target_names[abs(lit)]*(1 if lit > 0 else -1)
                      for lit in row if abs(lit) in target_names)
        used = {abs(lit) for lit in short}
        pads = []
        for name in range(1,width+1):
            if len(pads) == 3-len(short):
                break
            if name not in used:
                pads.append(name)
        for signs in product((1,-1),repeat=len(pads)):
            result.append(short+tuple(s*v for s,v in zip(signs,pads)))
    if len(result) != len(rows):
        raise AssertionError("coordinate restriction changed the uniform mean of the full loss")
    return tuple(result)


class OrdinaryRankPrint:
    """A proper print on rank or support-union coordinates, with packed free-bit inverses."""

    def __init__(self, rows, *, names=None, preserve_profile=False):
        self.original,self.names = proper_rows(rows,names)
        self.used = {abs(lit) for row in self.original for lit in row}
        self.spectrum = walsh_eighths(self.original,{v:1 << v for v in self.used})
        pivots = {}
        self.basis = [a for a in sorted(self.spectrum) if a and insert(pivots,a)]
        self.rank = len(self.basis)
        self.union = list(active_bits(reduce(or_,self.basis,0)))
        # Every supported direction lives on the union of any spanning basis.
        self.preserve_profile = preserve_profile
        self.section = self.union if preserve_profile else sorted(pivots)
        d = len(self.section)
        self.width = max(3,d) if self.original else 0
        selected = set(self.section)
        outside = [i for i in range(self.names) if i not in selected]
        self.padding = outside[:self.width-d]
        self.free = outside[self.width-d:]
        self.rows = _compact_rows(self.original,self.section,self.width)
        if not preserve_profile:
            columns = [self._syndrome(1 << i) for i in self.section]
            self.coordinates = coordinate_solver(columns)
        self.layers = [Counter() for _ in range(4)]
        for old,weight in self.spectrum.items():
            self.layers[old.bit_count()][gather(old,self.section)] += weight

    def _syndrome(self, word):
        return sum(((word & a).bit_count()%2) << j for j,a in enumerate(self.basis))

    def compress(self, word):
        if type(word) is not int or not 0 <= word < 1 << self.names:
            raise ValueError("original word outside its declared names")
        if self.preserve_profile:
            active = gather(word,self.section)
        else:
            active = self.coordinates(self._syndrome(word))
        compact = active | (gather(word,self.padding) << len(self.section))
        return compact,gather(word,self.free)

    def lift(self, compact, free=0):
        if type(compact) is not int or not 0 <= compact < 1 << self.width:
            raise ValueError("compact word outside its declared names")
        if type(free) is not int or not 0 <= free < 1 << len(self.free):
            raise ValueError("free index outside this named fiber")
        outside = scatter(compact >> len(self.section),self.padding) | scatter(free,self.free)
        active = compact & ((1 << len(self.section))-1)
        if not self.preserve_profile:
            active ^= self.coordinates(self._syndrome(outside))
        return outside | scatter(active,self.section)

    def truth_counts(self, compact):
        """Recover the original number of clauses with exactly k true literals, k=0,1,2,3."""
        sums = [sum(weight*(1-2*((mask & compact).bit_count()%2)) for mask,weight in layer.items())
                for layer in self.layers]
        matrix = ((1,1,1,1),(3,1,-1,-3),(3,-1,-1,3),(1,-1,1,-1))
        return tuple(sum(x*y for x,y in zip(row,sums))//8 for row in matrix)

    def thermal_mass(self, compact, local):
        return prod(weight**count for weight,count in zip(local,self.truth_counts(compact),strict=True))

    def complete_native(self, compact, t, decorated, rng):
        """Complete a true compact junction draw with the full original conditional."""
        from winding_at_signed_five_row_junctions import complete_source_word
        if not self.original:
            raise ValueError("the native paths require at least one source clause")
        word = self.lift(compact,rng.getrandbits(len(self.free)))
        sources = {v:(word >> (v-1)) & 1 for v in self.used}
        partial = complete_source_word(self.original,decorated,t,sources,rng)
        last = max(self.used)
        full = {v:(word >> (v-1)) & 1 for v in range(1,self.names+1)}
        full.update({v+self.names-last:b for v,b in partial.items() if v > last})
        return full

    def exact_native(self, t, decorated, rng):
        """Enumerate compact junctions, lift uniformly and sample all original named path bits."""
        from passive_packet_perfect_sample import weighted_index
        from winding_at_signed_five_row_junctions import thermal_table
        if not self.original:
            raise ValueError("the native paths require at least one source clause")
        table = thermal_table(decorated,t)
        masses = [self.thermal_mass(w,table) for w in range(1 << self.width)]
        compact = weighted_index(masses,rng)
        full = self.complete_native(compact,t,decorated,rng)
        normalizer = sum(masses) * (1 << (len(self.original)+1+len(self.free)))
        return normalizer,full
