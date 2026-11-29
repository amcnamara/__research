"""Decode an imperfect matching into a signed old word and price its measured guard defects."""

from dataclasses import dataclass
from itertools import count
from alternating_cycle_distance_for_dense_gibbs_checks import is_matching
from pinned_gate_sign_cnf import zero_pad_rows
from physical_gibbs_comparisons_on_signed_matching_sources import checksum, read_source
from semilinear_shift_grouping import xor_clauses
from temporary_disagreements_on_guarded_matching_sources import GuardedRepairs


@dataclass(frozen=True)
class RoundedWord:
    word: int
    failed: tuple
    inactive: int
    discrepancies: int
    cost: int
    dense: tuple
    wire_discrepancies: int
    helper_ones: int


class GuardInteractions:
    """Read the weighted terms directly from the signed occurrence packets."""

    def __init__(self, parent, source=None):
        self.parent = parent
        self.source = source if source is not None else read_source(parent.clauses, parent.width)
        source = self.source
        packets = {tuple(sorted(i+1 for i,_ in p)): j for j,p in enumerate(source.packets)}
        self.weights = [1]*len(source.packets)
        self.wire_packets = set()
        self.wires = {}
        helpers = iter(parent.helpers)
        for name, group in enumerate(parent.copies):
            if len(group) < 2:
                continue
            leaves = tuple(next(helpers) for _ in group)
            self.wires[name] = leaves
            for a,b,z in zip(group,group[1:]+group[:1],leaves,strict=True):
                j = packets[tuple(sorted((a,b,z)))]
                self.wire_packets.add(j)
                if 1 <= name <= parent.variables:
                    self.weights[j] = max(1,(len(group)-1)//2)
        if next(helpers,None) is not None:
            raise ArithmeticError("unassigned occurrence wire")
        counts = [1]+[len(parent.copies[v])-1 for v in range(1,parent.variables+1)]
        self.factor = max(1,max(counts)//2)
        self.clause_guards = tuple(g-1 for g in parent.copies[parent.variables+1][parent.variables:])
        self.helper_mask = sum(1 << (g-1) for g in parent.helpers)

    def interactions(self):
        """Enumerate (binary site, ternary packet, selected position, sign, disagreement cost)."""
        shared = set(self.source.shared)
        for j,packet in enumerate(self.source.packets):
            for position,(site,sign) in enumerate(packet):
                if site in shared:
                    yield site,j,position,sign,self.weights[j]


class GuardDecoder(GuardInteractions):
    """Use the indexed incidence map generated from the original proper SAT instance."""

    def __init__(self, parent):
        self.repairs = GuardedRepairs(parent)
        super().__init__(parent, self.repairs.old)

    def project(self, split_word):
        p = self.parent
        raw = self.repairs.printed.decode(split_word)
        guess = 0
        for v, group in enumerate(p.copies[1:p.variables+1]):
            ones = sum(raw >> (copy-1) & 1 for copy in group[1:])
            guess |= int(2*ones > len(group)-1) << v
        failed = tuple(j for j,row in enumerate(p.original)
                       if not any((guess >> (abs(lit)-1) & 1) == (lit > 0) for lit in row))
        inactive = sum(1-(raw >> g & 1) for g in self.clause_guards)
        discrepancy = total = wire = 0
        for j,(packet,ports) in enumerate(zip(self.repairs.old.packets,self.repairs.logical,strict=True)):
            local = sum(((raw >> i) ^ (split_word >> port)) & 1 for (i,_),port in zip(packet,ports,strict=True))
            discrepancy += local
            total += self.weights[j]*local
            if j in self.wire_packets:
                wire += local
        dense = tuple(checksum(raw,p.width,q,(1,),0) for q in p.queries())
        return RoundedWord(guess,failed,inactive,discrepancy,inactive+total,dense,wire,(raw & self.helper_mask).bit_count())

    def decode(self, matching):
        g = self.repairs.graph
        if not is_matching(g,matching):
            raise ValueError("a perfect matching of the printed split graph is required")
        return self.project(g.old_word(matching))

    def active_profile(self, gate_values, occurrences):
        """Encode arbitrary clause-occurrence values at full activity, selecting a true literal if available."""
        p = self.parent
        if type(gate_values) is not int or not 0 <= gate_values < 1 << p.variables:
            raise ValueError("invalid variable gate values")
        occurrences = tuple(tuple(row) for row in occurrences)
        if len(occurrences) != len(p.original) or any(
                len(row) != 3 or any(b not in (0,1) for b in row) for row in occurrences):
            raise ValueError("three Boolean occurrence values are needed in every clause")
        values = [[] for _ in p.copies]
        guard = p.variables+1
        values[guard] = [1]*len(p.copies[guard])
        for v in range(1,guard):
            x = (gate_values >> (v-1)) & 1
            values[v].append(x)
            values[guard+v].append(1-x)
        for j,(row,bits) in enumerate(zip(p.original,occurrences,strict=True)):
            truths = tuple(b ^ (lit<0) for b,lit in zip(bits,row,strict=True))
            picked = truths.index(1) if any(truths) else 0
            selects = tuple(int(i==picked) for i in range(3))
            private = (*selects,selects[0]+selects[1],*(max(0,b-a) for b,a in zip(truths,selects,strict=True)))
            for i,b in enumerate(private,2*p.variables+2+7*j):
                values[i] = [b]*len(p.copies[i])
            for lit,b in zip(row,bits,strict=True):
                values[abs(lit)].append(b)
        raw = 0
        for name,(group,bits) in enumerate(zip(p.copies,values,strict=True)):
            for copy,b in zip(group,bits,strict=True):
                raw |= b << (copy-1)
            if name in self.wires:
                for a,b,z in zip(bits,bits[1:]+bits[:1],self.wires[name],strict=True):
                    raw |= int(a<b) << (z-1)
        return self._specified_projection(raw)

    def encode(self, word):
        """From any old Boolean assignment return a matching attaining exactly its verifier loss."""
        occurrences = [tuple((word >> (abs(lit)-1)) & 1 for lit in row) for row in self.parent.original]
        return self.active_profile(word,occurrences)

    def guard_island(self, variable, ascending_helper):
        p = self.parent
        if not 0 <= variable < p.variables or ascending_helper not in (0,1):
            raise ValueError("a variable-check position and binary helper are required")
        guard = p.variables+1
        companion, = p.copies[guard+1+variable]
        raw = p.lift() ^ (1 << (p.copies[guard][variable]-1)) ^ (1 << (companion-1))
        raw ^= ascending_helper << (self.wires[guard][variable-1]-1)
        return self._specified_projection(raw)

    def _specified_projection(self, raw):
        matched = self.repairs.representative(raw)
        if self.repairs.printed.decode(self.repairs.graph.old_word(matched)) != raw:
            raise ArithmeticError("the local packet choices changed a designated parent bit")
        return matched


class DefectBudget:
    """A proper ternary formula with one auxiliary completion per split word of cost at most the cap."""

    def __init__(self, decoder, cap, *, order=None):
        split = decoder.repairs.split
        if type(cap) is not int or not 0 <= cap <= len(split.masters):
            raise ValueError("invalid alias budget")
        indices = range(len(split.masters))
        self.order = indices if order is None else tuple(order)
        if order is not None and (any(type(j) is not int for j in self.order)
                                  or sorted(self.order) != list(indices)):
            raise ValueError("the budget must count every alias exactly once")
        self.decoder, self.cap = decoder, cap
        self.base = split.source.variables
        pads = tuple(range(self.base+1,self.base+4))
        fresh = count(pads[-1]+1)
        rows = list(split.source.clauses)+zero_pad_rows(pads)
        previous = [-pads[0]]+[pads[0]]*(cap+1)
        self.flags = []
        for j in self.order:
            master = split.masters[j]
            d = next(fresh)
            rows.extend(sorted(xor_clauses((master+1,split.original.variables+j+1,d),0)))
            following = [-pads[0]]
            for level in range(1,cap+2):
                z = next(fresh)
                yes,no = previous[level-1],previous[level]
                rows.extend(((-d,-yes,z),(-d,yes,-z),(d,-no,z),(d,no,-z)))
                following.append(z)
            self.flags.append((d,tuple(following[1:])))
            previous = following
        rows.append((-previous[-1],pads[1],pads[2]))
        self.clauses, self.variables = tuple(rows), next(fresh)-1

    def extension(self, raw):
        if type(raw) is not int or not 0 <= raw < 1 << self.base:
            raise ValueError("invalid split word")
        defects = self.decoder.repairs.split.defects(raw)
        prefix = 0
        for j,(d,flags) in zip(self.order,self.flags,strict=True):
            value = (defects >> j) & 1
            raw |= value << (d-1)
            prefix += value
            for k,z in enumerate(flags,1):
                raw |= int(prefix>=k) << (z-1)
        return raw

    def query(self, mode):
        """The old first/second readings separately, or the common zero test as one two-row trit sum."""
        p = self.decoder.parent
        (first,), (second,) = p.queries()
        if mode == "first":
            selected = (first,)
        elif mode == "second":
            selected = (second,)
        elif mode == "common":
            selected = ((1 << p.width)^first,(1 << p.width)^first^second)
        else:
            raise ValueError("unknown measurement")
        printed = self.decoder.repairs.printed
        width = printed.source.variables
        translated = [printed.translate(row) for row in selected]
        return tuple((row % (1 << width)) | ((row >> width) << self.variables) for row in translated)


def flat_no_formula(pairs, *, blocks=1):
    """Every Boolean word loses one of eight rows per private pair, for either central sign."""
    if type(pairs) is not int or pairs < 1 or type(blocks) is not int or blocks < 1:
        raise ValueError("positive pair and block counts are required")
    if pairs == 1 and blocks > 2:
        raise ValueError("use two different boundary pairs along a chain of blocks")
    pos, neg, force = [], [], []
    for j in range(pairs):
        a,b,c = (2+3*j+i for i in range(3))
        pos.append((1,a,b))
        neg.append((-1,a,b))
        for u,v in ((0,1),(1,0),(1,1)):
            for z in (c,-c):
                force.append((-a if u else a,-b if v else b,z))
    cell = pos+neg+force
    rows, used, shared = [], 0, None
    for _ in range(blocks):
        names = [0]
        for i in range(1,2+3*pairs):
            if shared is not None and i == 4:
                names.append(shared)
            else:
                used += 1
                names.append(used)
        rows.extend(tuple(names[abs(lit)]*(1 if lit>0 else -1) for lit in row) for row in cell)
        shared = names[-1]
    return tuple(rows), used
