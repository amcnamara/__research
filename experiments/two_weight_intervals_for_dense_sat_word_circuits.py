"""Polynomial-size positive SAT readout with two successive shared inversion circuits."""

from dataclasses import dataclass
from math import comb

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter
from check_shared_negations_on_matching_products import pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from coupling_missing_addresses_in_punctured_sat_lists import address_census
from fair_coin_circuits_for_named_matching_witnesses import invert_all
from hamming_weight_census_on_distinct_signed_sat_rows import aggregate_interval
from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds
from sat_witness_inversions_on_permissions_and_binary_addresses import write_fields
from three_positive_strata_on_dense_signed_sat_lists import append_module, measurements, rank_wires


@dataclass(frozen=True)
class Intervals:
    n: int
    b: int
    r: int
    width: int
    stride: int
    address_lo: int
    address_steps: int
    sign_steps: int
    heavy_limit: int

    @property
    def size(self):
        return 7*comb(self.n, 3)-self.r

    @property
    def sign_base(self):
        return 3*self.n*self.b-3*self.r

    def weight_band(self, j):
        low = max(0, j*self.stride-3*self.r//self.b)
        high = min(self.n, (j+1)*self.stride-1)+3*self.heavy_limit
        return low, high

    def not_bound(self):
        # Narrower clipped first and last bands can improve this bound.
        width = min(self.n, self.stride-1+3*self.r//self.b) + 3*self.heavy_limit
        return (self.address_steps+self.sign_steps).bit_length(), width.bit_length()


def price_intervals(n, removed, stride=100, width=None):
    b = comb(n-1, 2)
    if n < 3 or not 0 <= removed < b or stride < 1:
        raise ValueError("expected a positive stride and an omission count in the unique range")
    if width is None:
        width = max(1, b//4)
    if width < 1 or b-2*width+2 <= 0:
        raise ValueError("address interval must leave positive heavy-site mass")
    census = address_census(n)
    counts = [census[k] for k in range(max(census)+1)]
    low, high = aggregate_interval(counts, 7*comb(n,3)-removed)
    return Intervals(n, b, removed, width, stride, low, (high-low)//width,
                     (n*b+3*removed)//(stride*b), min(n, 3*removed//(b-2*width+2)))


def site_slot_scores(circuit, fields, site):
    """Unary per-slot scores |a|-1[a=i] and |a|+1[a=i and negative]."""
    minus, plus = [], []
    weight = site.bit_count()
    for bits, sign, ordered in fields:
        covers = circuit.fold(8, (wire for j,wire in enumerate(bits) if site >> j & 1), 1)
        outside = circuit.fold(14, (wire for j,wire in enumerate(bits) if not (site >> j & 1)), 0)
        minus.extend(ordered[1:weight])
        minus.append(circuit.gate(8, (ordered[weight], outside)))
        minus.extend(ordered[weight+1:-1])
        plus.extend(ordered[1:weight+1])
        plus.append(circuit.gate(14, (ordered[weight+1], circuit.gate(8, (sign, covers)))))
        plus.extend(ordered[weight+2:-1])
    return tuple(minus), tuple(plus)


def interval_indicators(circuit, thresholds, complements):
    one = circuit.gate(1, ())
    return [circuit.gate(8, (start, end))
            for start,end in zip([one, *thresholds], [*complements, one])]


def select(circuit, choices, values):
    return circuit.fold(14, (circuit.gate(8, (chosen, value)) for chosen,value in zip(choices,values)), 0)


@dataclass
class WordCircuit:
    intervals: Intervals
    row: Circuit
    observations: tuple
    final: Circuit
    outputs: tuple
    energy_wires: tuple
    heavy_wires: tuple
    padding: tuple
    paid_band: tuple

    def measure(self, rows):
        if len(rows) != self.intervals.size:
            raise ValueError("wrong indexed clause count")
        fields = [write_fields((row,), self.intervals.n.bit_length()) for row in rows]
        columns = self.row.evaluate(pack(fields,self.row.inputs), (1 << len(rows))-1)
        groups = {group for group,_ in self.observations}
        sums = {group: sum(columns[wire].bit_count() for wire in group) for group in groups}
        return sum(int(sums[group] >= threshold) << j
                   for j,(group,threshold) in enumerate(self.observations))

    def flatten(self):
        size = self.intervals.size
        program = Circuit(size*self.row.inputs)
        groups = list(dict.fromkeys(group for group,_ in self.observations))
        columns = {wire: [] for group in groups for wire in group}
        for j in range(size):
            start = j*self.row.inputs
            wires = append_module(program, self.row, range(start,start+self.row.inputs))
            for wire,values in columns.items():
                values.append(wires[wire])
        sorted_groups = {group: sorted_thresholds(program, [value for wire in group for value in columns[wire]])
                         for group in groups}
        observed = [sorted_groups[group][min(len(sorted_groups[group])-1, max(0,k))]
                    for group,k in self.observations]
        mapping = append_module(program, self.final, observed)
        return program, [mapping[out] for out in self.outputs]


def compile_intervals(n, removed, stride=100, width=None):
    bank = price_intervals(n, removed, stride, width)
    p = n.bit_length()
    row = Circuit(3*(p+1))
    fields = []
    for j in range(3):
        bits = list(range(j*(p+1), j*(p+1)+p))
        fields.append((bits, bits[-1]+1, sorted_thresholds(row, bits)))
    observations = {}

    def observe(group, k):
        key = (tuple(group), k)
        if key not in observations:
            observations[key] = len(observations)
        return observations[key]

    addresses = tuple(w for bits,_,_ in fields for w in bits)
    signs = tuple(sign for _,sign,_ in fields)
    starts = [bank.address_lo+j*bank.width for j in range(bank.address_steps+1)]
    addr_tests = [observe(addresses, h) for h in starts[1:]]
    sign_tests = [observe(signs, bank.sign_base+j*stride*bank.b) for j in range(1, bank.sign_steps+1)]
    site_data = []
    for i in range(1,n+1):
        minus, plus = site_slot_scores(row, fields, i)
        flags = [observe(minus, h+bank.b-bank.width+1-7*bank.b) for h in starts]
        lights = [observe(plus, h+bank.width+3*bank.b) for h in starts]
        tails, tests = measurements(n, i, removed, row)
        site_data.append((flags, lights, [observe((w,), k) for w,k in tails],
                          [observe((w,), k) for w,k in tests]))

    circuit = Circuit(len(observations))
    opposites = invert_all(circuit, [*addr_tests, *sign_tests])
    addr_bins = interval_indicators(circuit, addr_tests, opposites[:len(addr_tests)])
    sign_bins = interval_indicators(circuit, sign_tests, opposites[len(addr_tests):])
    rails, site_reads, flags = [], [], []
    for heavy_tests, light_tests, tails, tests in site_data:
        flag = select(circuit, addr_bins, heavy_tests)
        light = select(circuit, addr_bins, light_tests)
        prefix, ranks = rank_wires(circuit, tails, tests)
        site_reads.append((len(rails), prefix, flag))
        flags.append(flag)
        rails.append(circuit.gate(14, (flag, light)))
        rails.extend(circuit.gate(8, (flag, w)) for w in ranks)

    bands = [bank.weight_band(j) for j in range(len(sign_bins))]
    base = max(low for low,_ in bands)
    padding = [circuit.fold(14, (choice for choice,(low,_) in zip(sign_bins,bands) if base-low >= j), 0)
               for j in range(1,base+1)]
    padded = [*rails, *padding]
    end = min(len(padded), base+max(high-low for low,high in bands))
    inverter, indices = layer_inverter(len(padded), range(base,end+1))
    inverted = append_module(circuit, inverter, padded)
    opposite = [inverted[k] for k in indices]
    outputs = []
    for start, prefix, flag in site_reads:
        inside = circuit.fold(14, (circuit.gate(8, (w, opposite[start+j+1]))
                                    for j,w in enumerate(prefix)), 0)
        outputs.append(circuit.gate(14, (opposite[start], circuit.gate(8, (flag, inside)))))
    return WordCircuit(bank, row, tuple(observations), circuit, tuple(outputs), tuple(rails),
                       tuple(flags), tuple(padding), (base,end))
