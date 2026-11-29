"""Put every input-dependent microscopic field in a single unsigned raw endpoint per row."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

from arithmetic_routing_and_numbered_native_rows import IndexedNativePrint
from affine_selector_fourier_groups import affine_space
from coded_inputs_for_the_physical_gap import BalancedPacketPrint, gate_count
from three_gibbs_levels_on_adjacent_sat_restrictions import gate_hub_inventory
from visible_sharing import kernel_basis


@dataclass(frozen=True)
class EndpointPackets:
    header: tuple
    packets: tuple

    def source(self, choices):
        selected = tuple(choices)
        if len(selected) != len(self.packets) or any(
                not 0 <= choice < len(options) for choice,options in zip(selected,self.packets)):
            raise ValueError("one valid alternative is required per packet")
        body = tuple(c for options,i in zip(self.packets,selected) for c in options[i])
        return self.header + body

    def native(self, choices, decorated):
        return IndexedNativePrint(self.source(choices),decorated)

    def lookup(self, decorated):
        return BalancedPacketPrint(self.header,self.packets,decorated)


def sign_word(rows):
    return tuple(tuple(v>0 for v in clause) for clause in rows)


def freeze_signs(header, packets, switched, shared):
    """Double the old sheets, identify one unswitched site and fix all signs by ordering each pair."""
    header = tuple(tuple(c) for c in header)
    packets = tuple(tuple(tuple(tuple(c) for c in rows) for rows in opts) for opts in packets)
    names = {abs(v) for c in header for v in c}
    switched = frozenset(switched)
    if not switched <= names or shared not in names-switched:
        raise ValueError("the shared site must appear in the fixed header and stay unswitched")
    if not packets or any(not opts or not opts[0] for opts in packets):
        raise ValueError("nonempty packet alternatives required")
    signed = Counter(v for row in header for v in row)
    for opts in packets:
        local = Counter(v for c in opts[0] for v in c)
        if any(abs(v) not in names for v in local):
            raise ValueError("the fixed header must cover all old names")
        if any(Counter(v for c in rows for v in c) != local for rows in opts[1:]):
            raise ValueError("all alternatives must have the same signed name counts")
        signed.update(local)
    gauge = {v for v in names-switched if signed[v] > signed[-v]}
    width = max(names)

    def sheet_row(clause, sheet):
        if len(clause) != 3 or any(type(v) is not int or not v for v in clause) or len(set(map(abs,clause))) != 3:
            raise ValueError("each old clause must have three distinct sites")
        result = []
        for v in clause:
            site = abs(v)
            name = site + (sheet*width if site != shared else 0)
            flip = (site in gauge) ^ (sheet == 1 and site in switched)
            result.append(-name if (v < 0) ^ flip else name)
        return tuple(result)

    def transform(rows):
        result = []
        for clause in rows:
            pair = [sheet_row(clause,0),sheet_row(clause,1)]
            selected = [i for i,v in enumerate(clause) if abs(v) in switched]
            if len(selected)==1 and pair[0][selected[0]]>0:
                pair.reverse()
            result.extend(pair)
        return tuple(result)

    prepared = []
    for opts in packets:
        alternatives = tuple(transform(rows) for rows in opts)
        signs = sign_word(alternatives[0])
        if any(sign_word(rows) != signs for rows in alternatives[1:]):
            raise ValueError("a varying position has signs outside the single switched shore")
        prepared.append(alternatives)
    return EndpointPackets(transform(header),tuple(prepared))


def join_categories(broad, narrow):
    """Give two fixed-sign body banks weights 31 and 97 and join them by an always satisfiable new row."""
    zero = lambda bank: bank.source([0]*len(bank.packets))
    broad_rows, narrow_rows = zero(broad), zero(narrow)
    unit = lcm(len(broad_rows),len(narrow_rows))
    left_count, right_count = 31*unit//len(broad_rows),97*unit//len(narrow_rows)
    left_names = {abs(v) for c in broad.header for v in c}
    right_names = {abs(v) for c in narrow.header for v in c}
    first_right = max(left_names)+1
    right_map = {v:first_right+j for j,v in enumerate(sorted(right_names))}

    def right(c):
        return tuple(right_map[abs(v)]*(1 if v>0 else -1) for v in c)

    def expand(rows, multiplicity, translate=None):
        transformed = map(translate,rows) if translate else rows
        return tuple(c for c in transformed for _ in range(multiplicity))

    bridge = (-min(left_names),-min(right_map.values()),-1-max(right_map.values()))
    header = expand(broad.header,left_count) + expand(narrow.header,right_count,right) + (bridge,)
    packets = tuple(tuple(expand(rows,left_count) for rows in opts) for opts in broad.packets)
    packets += tuple(tuple(expand(rows,right_count,right) for rows in opts) for opts in narrow.packets)
    base = EndpointPackets(header,packets)
    weighted = Counter(zero(base))
    old_rows = sum(weighted.values())
    copies = 1
    while True:
        gates,hubs = gate_hub_inventory({row:count*copies for row,count in weighted.items()})
        if 2*gates > 7*copies*old_rows:
            raise ValueError("the positive old literal count exceeds half the total")
        if hubs <= 24*copies*old_rows:
            break
        if copies == 1 << 14:
            raise ArithmeticError("uniform square-padding bound exceeded")
        copies *= 2
    if copies > 1:
        header = expand(header,copies)
        packets = tuple(tuple(expand(rows,copies) for rows in opts) for opts in packets)
    return EndpointPackets(header,packets), 128*unit*copies


def conjunction_endpoint(block_size, first_gate, first_clause):
    """Read the first argument of this old clause's conjunction in its actual passive hub."""
    if block_size not in (19,25) or len(first_clause)!=3 or first_clause[0]>=0:
        raise ValueError("expected a negative first literal and an original block size")
    conjunction = first_gate + sum(v>0 for v in first_clause)
    group = 124*conjunction + 23
    return 16*group*block_size + (5 if block_size==19 else 7)


def endpoint_readout(baseline, alternate, row):
    """One fixed bit of the raw magnitude returns the binary alternative after a public XOR."""
    first,second = baseline.row(row),alternate.row(row)
    if first[:2]!=second[:2] or first[2]*second[2]<=0 or first[2]==second[2]:
        raise ValueError("the two alternatives need distinct same-sign raw endpoints here")
    if max(abs(first[2]),abs(second[2]))>=baseline.anchor:
        raise ValueError("expected two raw twin names")
    delta = abs(first[2]) ^ abs(second[2])
    bit = (delta & -delta).bit_length()-1
    return row, bit, (abs(first[2]) >> bit) & 1


def binary_endpoint_probes(family, decorated):
    """Precompute one magnitude bit for each binary packet whose first literal switches sheet."""
    if any(len(options)!=2 for options in family.packets):
        raise ValueError("binary endpoint alternatives required")
    baseline = family.native([0]*len(family.packets),decorated)
    alternate = family.native([1]*len(family.packets),decorated)
    start = gate_count(family.header)
    probes = []
    for opts in family.packets:
        addr = conjunction_endpoint(baseline.block_size,start,opts[0][0])
        probes.append(endpoint_readout(baseline,alternate,addr))
        start += gate_count(opts[0])
    return tuple(probes)


def read_endpoint_word(read, probes):
    bits = 0
    for i,(row,bit,offset) in enumerate(probes):
        observed = ((abs(read(row)[2]) >> bit) & 1) ^ offset
        bits |= observed << i
    return bits


def parity_evidence(scopes, charges):
    """Return a satisfying old word or an explicit inconsistent combination of actual equations."""
    masks = [sum(1 << (v-1) for v in edge) for edge in scopes]
    if not masks or not 0 <= charges < 1 << len(masks):
        raise ValueError("a nonempty signed parity system is required")
    width = max(masks).bit_length()
    model = affine_space(width,[(m,(charges >> i)&1) for i,m in enumerate(masks)])
    if model is not None:
        _,forms = model
        return 'word',sum((f & 1) << i for i,f in enumerate(forms))
    columns = [sum(((m >> j)&1) << i for i,m in enumerate(masks)) for j in range(width)]
    contradiction = next(c for c in kernel_basis(columns,len(masks)) if (charges&c).bit_count()%2)
    return 'contradiction',contradiction


def fixed_category_cuts(native, old_rows, body_rows):
    offset = 4*len(native.invert)
    return ((offset+Fraction(3*old_rows,32))/native.rows,
            (offset+Fraction(229*body_rows,1024))/native.rows)
