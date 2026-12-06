"""Polynomial-size shared inversion circuits throughout the unique distinct-clause regime."""

from dataclasses import dataclass
from itertools import combinations
from math import comb

from check_shared_negations_on_matching_products import pack
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from fair_coin_circuits_for_named_matching_witnesses import invert_all
from named_clique_witnesses_on_ordinary_edge_permissions import sorted_thresholds
from optimal_positive_address_cuts_on_dense_sat_lists import address_classes, row_flag, site_radius
from sat_witness_inversions_on_permissions_and_binary_addresses import write_fields


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def bin_sizes(n, upper):
    return tuple(choose(upper, j) * choose(n - 1 - upper, 2 - j) for j in range(3))


def upper_scopes(n, upper, start):
    return sum(choose(upper, j) * choose(n - upper, 3 - j) for j in range(start, 4))


def at_least(circuit, wires, k):
    if k <= 0:
        return circuit.gate(1, ())
    return circuit.fold(14, (circuit.fold(8, selected, 1) for selected in combinations(wires, k)), 0)


def measurements(n, site, removed, circuit):
    p = n.bit_length()
    covers, outside, negatives = [], [], []
    for slot in range(3):
        off = slot * (p + 1)
        covers.append(circuit.fold(8, (off + j for j in range(p) if site >> j & 1), 1))
        outside.append(circuit.fold(14, (off + j for j in range(p) if not site >> j & 1), 0))
        negatives.append(circuit.gate(8, (covers[-1], off + p)))
    mode, d = site_radius(n, site)
    if removed < d:
        flags = []
        for k in range(3):
            if mode != "any":
                flags.append(circuit.gate(14, (outside[k], negatives[k])))
            if mode != "all":
                sign = k * (p + 1) + p
                flags.append(circuit.gate(8, (covers[k], circuit.gate(14, (outside[k], sign)))))
        threshold = {"all": 3, "any": 1, "three": 3, "four": 4}[mode]
        always = sum(row_flag(scope, site, mode) for scope in combinations(range(1, n + 1), 3))
        return (), ((at_least(circuit, flags, threshold), 7 * always + 3 * d + 1),)

    upper = len(address_classes(n, site)[1])
    bins = bin_sizes(n, upper)
    height = min(upper, 2)
    strict = [circuit.gate(8, (a, b)) for a, b in zip(covers, outside)]
    levels = [at_least(circuit, strict, j) for j in range(4)]
    tails = []
    tests = []
    for q in range(height + 1):
        tail = sum(bins[q + 1:])
        if q:
            tails.append((levels[q], 7 * upper_scopes(n, upper, q) - sum(bins[q:]) + 1))
        claims = [levels[q + 1]]
        for k, negative in enumerate(negatives):
            rest = strict[:k] + strict[k + 1:]
            claims.append(circuit.gate(8, (negative, at_least(circuit, rest, q))))
        test = circuit.fold(14, claims, 0)
        tests.append((test, 7 * upper_scopes(n, upper, q + 1) + 3 * bins[q] - tail + 1))
    return tuple(tails), tuple(tests)


def rank_wires(circuit, tails, tests):
    prefix = circuit.gate(1, ())
    last = circuit.gate(0, ())
    prefixes, ranks = [], []
    for tail, test in zip((*tails, last), tests, strict=True):
        prefixes.append(prefix)
        ranks.append(circuit.gate(8, (prefix, circuit.gate(14, (tail, test)))))
        prefix = circuit.gate(8, (prefix, tail))
    return tuple(prefixes), tuple(ranks)


def bitwise_sort(values):
    """Descending Batcher network. Bit positions are separate parallel copies."""
    width = 1 << (len(values) - 1).bit_length()
    work = [*values, *([0] * (width - len(values)))]
    size = 2
    while size <= width:
        stride = size // 2
        while stride:
            for lo in range(0, width, 2 * stride):
                ascending = bool(lo & size)
                for a in range(lo, lo + stride):
                    b = a + stride
                    high, low = work[a] | work[b], work[a] & work[b]
                    work[a], work[b] = (low, high) if ascending else (high, low)
            stride //= 2
        size *= 2
    return work


def append_module(target, module, arguments):
    remap = list(arguments)
    for table, inputs in module.gates:
        remap.append(target.gate(table, (remap[i] for i in inputs)))
    return remap


@dataclass
class StratumCircuit:
    n: int
    rows: int
    row: Circuit
    counts: tuple
    sites: tuple
    final: Circuit
    outputs: tuple
    rails: int

    def evaluate(self, clauses):
        """Run actual row gates, parallel positive sorting networks, and final inverter."""
        if len(clauses) != self.rows:
            raise ValueError("wrong indexed clause count")
        encoded = [write_fields((c,), self.n.bit_length()) for c in clauses]
        values = self.row.evaluate(pack(encoded, self.row.inputs), (1 << self.rows) - 1)
        columns = tuple(dict.fromkeys(wire for wire, limit in self.counts))
        codes = {wire: j for j, wire in enumerate(columns)}
        row_bits = [0] * self.rows
        for j, wire in enumerate(columns):
            packed = values[wire].to_bytes((self.rows + 7) // 8, "little")
            for k in range(self.rows):
                row_bits[k] |= ((packed[k // 8] >> (k % 8)) & 1) << j
        ordered = bitwise_sort(row_bits)
        thresholds = []
        for wire, cutoff in self.counts:
            if cutoff <= 0 or cutoff > self.rows:
                thresholds.append(int(cutoff <= 0))
            else:
                thresholds.append((ordered[cutoff - 1] >> codes[wire]) & 1)
        final = self.final.evaluate(thresholds, 1)
        word = sum(final[w] << k for k, w in enumerate(self.outputs))
        return word, thresholds

    def flatten(self):
        """Materialize the same gates with the original row fields as the only inputs."""
        target = Circuit(self.rows * self.row.inputs)
        columns = {wire: [] for wire, limit in self.counts}
        for k in range(self.rows):
            start = k * self.row.inputs
            gates = append_module(target, self.row, range(start, start + self.row.inputs))
            for source, seen in columns.items():
                seen.append(gates[source])
        orders = {wire: sorted_thresholds(target, seen) for wire, seen in columns.items()}
        obs = [orders[wire][min(self.rows + 1, max(0, threshold))] for wire, threshold in self.counts]
        gates = append_module(target, self.final, obs)
        return target, [gates[k] for k in self.outputs]


def compile_strata(n, removed):
    if n < 3 or not 0 <= removed < comb(n - 1, 2):
        raise ValueError("expected a nonnegative puncture below the first ambiguity")
    row = Circuit(3 * (n.bit_length() + 1))
    raw_rules = [measurements(n, i, removed, row) for i in range(1, n + 1)]
    counts = tuple(dict.fromkeys(key for tails, tests in raw_rules for key in (*tails, *tests)))
    indices = {key: i for i, key in enumerate(counts)}
    sites = tuple((tuple(indices[x] for x in tails), tuple(indices[x] for x in tests))
                  for tails, tests in raw_rules)
    end = Circuit(len(counts))
    reads = [rank_wires(end, tails, tests) for tails, tests in sites]
    ranks = [wire for prefix, group in reads for wire in group]
    opposite = iter(invert_all(end, ranks))
    outputs = tuple(end.fold(14, (end.gate(8, (start, next(opposite))) for start in prefix), 0)
                    for prefix, group in reads)
    return StratumCircuit(n, 7 * comb(n, 3) - removed, row, counts, sites, end, outputs, len(ranks))
