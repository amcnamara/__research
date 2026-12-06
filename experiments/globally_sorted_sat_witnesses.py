"""Named witnesses on globally lexicographic lists of distinct proper ternary clauses."""
from itertools import combinations
from math import comb

from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from fair_coin_circuits_for_named_matching_witnesses import invert_all
from hamming_weight_census_on_distinct_signed_sat_rows import DistinctMobileClauses
from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds
from pinned_gate_sign_cnf import zero_pad_rows
from sat_witness_inversions_on_permissions_and_binary_addresses import as_mask, row_holds


def canonical(rows):
    return sorted((tuple(sorted(row,key=abs)) for row in rows),
                  key=lambda row: tuple((abs(v),v < 0) for v in row))


def reroute(walks):
    """Move the largest initial address first to its corresponding sorted endpoint."""
    starts = sorted(walk[0] for walk in walks)
    ends = sorted(walk[-1] for walk in walks)
    if len(set(starts)) != len(starts) or len(set(ends)) != len(ends):
        raise ValueError("duplicate endpoint")
    paths = []
    for a,b in zip(reversed(starts),reversed(ends)):
        if a & b != a:
            raise ValueError(f"ordered endpoints are incomparable at {a} and {b}")
        path = [a]
        missing = b ^ a
        while missing:
            bit = missing & -missing
            path.append(path[-1] | bit)
            missing -= bit
        paths.append(tuple(path))
    return paths


class PrefixMobileClauses(DistinctMobileClauses):
    """One moving row per fixed high address prefix and pair of false fillers."""
    def __init__(self,n,height,phases,filler_count,total_rows=None):
        if phases < 2 or height < phases+1 or filler_count < 2:
            raise ValueError("at least two phases, two fillers and one complete suffix are needed")
        self.n,self.height,self.suffix=n,height,phases+1
        self.table = 1 << height
        self.phases = tuple(range(4,4+phases))
        fillers = range(4+phases,4+phases+filler_count)
        if n < 2*self.table-1 or fillers[-1] >= self.table:
            raise ValueError("the filler and address banks must fit")
        self.pairs = list(combinations(fillers,2))
        self.fixed = list(zero_pad_rows((1,2,3)))
        self.fixed.extend((-a,-b,1) for a,b in combinations(self.phases,2))
        self.neutral = []
        for name in range(4,n+1):
            if name in self.phases:
                continue
            if self.table <= name < 2*self.table:
                phase = self.phase_at(name)
                if phase is None:
                    self.fixed.append((name,1,2))
                    self.neutral.append(name)
                else:
                    self.fixed.extend(((-name,phase,1),(name,-phase,1)))
            else:
                self.fixed.append((-name,1,2))
        self.walks = [tuple(self.table + prefix + (1 << step)-1
                            for step in range(self.suffix+1))
                      for prefix in range(0,self.table,1 << self.suffix)]
        self.mobile_count = len(self.pairs)*len(self.walks)
        if total_rows is not None:
            self.fill_to(total_rows)
        self.fixed = tuple(self.fixed)

    def phase_at(self,name):
        weight = ((name-self.table) & ((1 << self.suffix)-1)).bit_count()
        return self.phases[weight-1] if 1 <= weight <= len(self.phases) else None


def read_prefix_word(n,rows,phases):
    suffix_mask = (1 << (phases+1))-1
    for height in range(phases+1,n.bit_length()):
        bank = 1 << height
        if 2*bank-1 > n or bank <= 3+phases:
            continue
        for phase in (None,*range(1,phases+1)):
            names = [3+phase] if phase is not None else []
            for name in range(bank,2*bank):
                weight = (name & suffix_mask).bit_count()
                if weight in (0,phases+1) or weight == phase:
                    names.append(name)
            word = as_mask(v-1 for v in names)
            if all(row_holds(row,word) for row in rows):
                return word
    return None


class OrderedFields:
    def __init__(self,n,removed,coin=False):
        self.n = n
        self.rows = 7*comb(n,3)-removed
        self.width = n.bit_length()
        self.circuit = Circuit(3*self.rows*(self.width+1)+int(coin))

    def start(self,row,slot):
        if not 0 <= row < self.rows or not 0 <= slot < 3:
            raise ValueError("field outside the supplied list")
        return (3*row+slot)*(self.width+1)

    def sign(self,row,slot):
        return self.start(row,slot)+self.width

    def at_least(self,row,slot,threshold):
        start = self.start(row,slot)
        out = self.circuit.gate(1,())
        for j in range(self.width):
            out = self.circuit.gate(8 if threshold >> j & 1 else 14,(start+j,out))
        return out

    def face_reads(self,first,arity):
        """Positive tables for the first arity-1 bits and the inverse of the last bit."""
        sites = [(row,slot) for row in range(first,first+(1 << arity)-1)
                 for slot in range(3-arity,3)]
        tests = []
        for hole in range(1 << arity):
            signals = [bool(mask >> (arity-1-j) & 1)
                       for mask in range(1 << arity) if mask != hole for j in range(arity)]
            wires = (self.sign(row,slot) for keep,(row,slot) in zip(signals,sites) if keep)
            tests.append(self.circuit.fold(8,wires,1))
        return [self.circuit.fold(14,(t for hole,t in enumerate(tests)
                    if bool(hole >> (arity-1-j) & 1) != (j==arity-1)),0)
                for j in range(arity)]

    def first_block(self,i):
        return 7*(comb(self.n,3)-comb(self.n-i+1,3)),comb(self.n-i,2)

    def early_bits(self,i,removed):
        """On each promised list both rails are positive observations at the same row."""
        base,count = self.first_block(i)
        h = self.n-i
        if h<3 or removed>=count:
            raise ValueError("too many deletions for this first-address read")
        limit = next(s for s in range(1,h) if 4*(count-comb(h-s,2))>=count)
        assert 4*(count-comb(h-limit,2))<=3*count
        row = base+3*count
        return self.at_least(row,1,i+limit+1),self.sign(row,0)


def saturated_selector(n, *, random_last=False):
    if n<3:
        raise ValueError("a proper ternary instance needs three names")
    data = OrderedFields(n,0,random_last)
    circuit = data.circuit
    outputs = [data.early_bits(i,0)[0] for i in range(1,n-2)]
    tail = data.face_reads(data.rows-7,3)
    outputs.extend(tail[:-1])
    outputs.append(circuit.inputs-1 if random_last else circuit.gate(1,(tail[-1],)))
    return circuit,outputs


def anchor_selector(n,removed, *, random_last=False):
    """Majority over 2r+1 early first-address groups, allowing arbitrary row deletions."""
    if removed==0:
        return saturated_selector(n,random_last=random_last)
    anchor_count = 2*removed+1
    if removed < 0 or anchor_count > n//2 or n-anchor_count < 3:
        raise ValueError("too few early groups for the independent anchors")
    data = OrderedFields(n,removed,random_last)
    circuit = data.circuit
    rails = [data.early_bits(i,removed) for i in range(1,anchor_count+1)]
    per_site = [[] for _ in range(n-anchor_count)]
    for i,(one,zero) in enumerate(rails,1):
        base,count = data.first_block(i)
        local_terms = [[] for _ in per_site]
        for shift in range(removed+1):
            start = base-shift
            if start<0 or start+7*count>data.rows:
                continue
            for truth,rail in enumerate((zero,one)):
                boundary = start+(3+truth)*count
                marker = circuit.fold(8,(rail,data.sign(boundary,0),
                                          data.at_least(boundary-1,1,n-1)),1)
                false_start = boundary if truth else start
                for j in range(anchor_count+1,n-1):
                    loc = false_start+3*(count-comb(n-j+1,2))+n-j
                    bit = data.at_least(loc,2,j+2)
                    local_terms[j-anchor_count-1].append(circuit.gate(8,(marker,bit)))
                last = data.face_reads(false_start+3*count-3,2)
                for target,bit in zip(local_terms[-2:],last):
                    target.append(circuit.gate(8,(marker,bit)))
        for target,terms in zip(per_site,local_terms):
            target.append(circuit.fold(14,terms,0))
    decoded = [sorted_thresholds(circuit,signals)[removed+1] for signals in per_site]
    decoded[-1] = circuit.inputs-1 if random_last else circuit.gate(1,(decoded[-1],))
    return circuit,[*(one for one,zero in rails),*decoded]


def suffix_selector(n,removed):
    """Invert only the short suffix that may escape the positive first-address reads."""
    if removed < 0:
        raise ValueError("negative deletion budget")
    k = next((v for v in range(3,n+1) if comb(v//2,2)>removed),None)
    if k is None:
        raise ValueError("insufficient sensitive suffix triples")
    data = OrderedFields(n,removed)
    circuit = data.circuit
    tail_start = 7*(comb(n,3)-comb(k,3))
    inverted = []
    for j in range(1,k+1):
        lower,upper = j-1,k-j
        high_side = upper<=lower
        many,few = max(lower,upper),min(lower,upper)
        sensitive = comb(many,2)
        base = 7*(comb(k,3)-comb(k-few,3) if high_side else comb(upper,3))
        row_flags = []
        name = n-k+j
        for row in range(tail_start,data.rows):
            hits = []
            for slot in range(3):
                ge = data.at_least(row,slot,name)
                gt = data.at_least(row,slot,name+1) if name<n else circuit.gate(0,())
                hits.append(circuit.gate(14,(gt,circuit.gate(8,(ge,data.sign(row,slot))))))
            row_flags.append(circuit.fold(14 if high_side else 8,hits,0 if high_side else 1))
        inverted.append(sorted_thresholds(circuit,row_flags)[base+3*sensitive+1])
    early = [data.early_bits(i,removed)[0] for i in range(1,n-k+1)]
    return circuit,[*early,*invert_all(circuit,inverted)]


def ordered_weight_gain(bits):
    """Maximum total Hamming gain in a strictly increasing matching of cube addresses."""
    size = 1 << bits
    tree = [0]*(size+1)

    def prefix_max(end):
        weight = 0
        while end:
            weight = max(weight,tree[end])
            end -= end & -end
        return weight

    for source in range(size):
        free = size-1-source
        added = free
        while True:
            # Destinations decrease within a row, so none of this source's
            # earlier updates lies in the strict prefix read at this destination.
            target = source | added
            score = prefix_max(target)+added.bit_count()
            index = target+1
            while index<=size:
                tree[index] = max(tree[index],score)
                index += index & -index
            if not added:
                break
            added = (added-1) & free
    return prefix_max(size)
