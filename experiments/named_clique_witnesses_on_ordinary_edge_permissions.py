"""Named clique search on the complete input cube, with shared inversions charged."""

from itertools import combinations

from check_residue_and_shared_inverters_on_clique_permissions import thresholds
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from fair_coin_circuits_for_named_matching_witnesses import clip_two


def bits_of(indices):
    return sum(1 << i for i in indices)


class CliqueCatalogue:
    def __init__(self, vertices, target):
        if not 2 <= target <= vertices:
            raise ValueError("target must be between two and the vertex count")
        self.vertices = vertices
        self.target = target
        self.edges = tuple(combinations(range(vertices), 2))
        self.edge_index = {edge: i for i, edge in enumerate(self.edges)}
        self.words = []
        self.requirements = []
        for group in combinations(range(vertices), target):
            self.words.append(bits_of(group))
            self.requirements.append(bits_of(self.edge_index[e] for e in combinations(group, 2)))

    def live(self, graph):
        return [i for i, need in enumerate(self.requirements) if need & graph == need]

    def first(self, graph):
        return next((word for word, need in zip(self.words, self.requirements)
                     if need & graph == need), 0)

    def edge_mask(self, edges):
        return bits_of(self.edge_index[tuple(sorted(e))] for e in edges)

    def all_but_two_anchors(self):
        anchors = self.target - 2
        fixed = self.edge_mask(e for e in self.edges if e[0] < anchors)
        free = [self.edge_index[e] for e in self.edges if e[0] >= anchors]
        return fixed, free

    def paired_graph(self):
        count = self.target - 1
        if 2*count + 1 > self.vertices:
            raise ValueError("insufficient vertices for these pairs")
        pairs = [(2*i + 1, 2*i + 2) for i in range(count)]
        graph = self.edge_mask(e for e in self.edges if e[1] <= 2*count and e not in pairs)
        return graph, pairs


def edge_vectors(catalogue, prime):
    """Coordinates in the second exterior power of a Vandermonde column space."""
    dimension = catalogue.vertices - catalogue.target + 2
    columns = [[pow(v + 1, i, prime) for i in range(dimension)] for v in range(catalogue.vertices)]
    coordinates = list(combinations(range(dimension), 2))
    return [[(columns[u][a]*columns[v][b] - columns[u][b]*columns[v][a]) % prime
             for a, b in coordinates] for u, v in catalogue.edges]


def extend_basis(basis, vector, prime):
    row = vector.copy()
    for pivot, previous in basis:
        if row[pivot]:
            multiplier = row[pivot]
            row = [(x - multiplier*y) % prime for x, y in zip(row, previous)]
    if not any(row):
        return basis
    pivot = next(i for i, x in enumerate(row) if x)
    inverse = pow(row[pivot], -1, prime)
    normalized = tuple((inverse*x) % prime for x in row)
    return tuple(sorted((*basis, (pivot, normalized))))


def exact_rank_table(catalogue, prime=65537):
    """Full absent span is infeasible and may share rank zero with a hyperplane."""
    vectors = edge_vectors(catalogue, prime)
    ambient = len(vectors[0])
    total = 1 << len(vectors)
    ranks = [0]*total
    bases = [()]
    for missing in range(total):
        if missing:
            bit = missing & -missing
            bases.append(extend_basis(bases[missing ^ bit], vectors[bit.bit_length()-1], prime))
        ranks[(total-1) ^ missing] = max(0, ambient-1-len(bases[missing]))
    return ranks


def rank_indicators(circuit, at_least):
    """Decode a sorted vector of threshold bits by one shared NOT per binary level."""
    intervals = [(0, len(at_least), circuit.gate(1, ()))]
    while any(hi - lo > 1 for lo, hi, flag in intervals):
        comparisons = [circuit.gate(8, (flag, at_least[(lo+hi)//2]))
                       for lo, hi, flag in intervals if hi - lo > 1]
        upper = circuit.fold(14, comparisons, 0)
        lower = circuit.gate(1, (upper,))
        following = []
        for lo, hi, flag in intervals:
            if hi - lo == 1:
                following.append((lo, hi, flag))
            else:
                mid = (lo+hi)//2
                following.extend(((lo, mid, circuit.gate(8, (flag, lower))),
                                  (mid, hi, circuit.gate(8, (flag, upper)))))
        intervals = following
    return [flag for lo, hi, flag in intervals]


def sorted_thresholds(circuit, values):
    """Batcher comparators sort K positive inputs with O(K log² K) gates."""
    length = 1 << (len(values)-1).bit_length()
    padded = [*values, *([circuit.gate(0, ())]*(length-len(values)))]
    block = 2
    while block <= length:
        distance = block//2
        while distance:
            for i in range(length):
                other = i ^ distance
                if other <= i:
                    continue
                pair = padded[i], padded[other]
                low, high = circuit.gate(8, pair), circuit.gate(14, pair)
                padded[i], padded[other] = (low, high) if i & block else (high, low)
            distance //= 2
        block *= 2
    return [circuit.gate(1, ()), *padded[:len(values)], circuit.gate(0, ())]


def catalogue_isolator(input_count, requirements, named_words, output_count, tapes):
    """Compile a fixed library using positive candidate thresholds on the data and tape."""
    size = len(tapes)
    h = (size-1).bit_length()
    if size != 1 << h:
        raise ValueError("the tape index needs an exact binary range")
    trials = len(tapes[0])
    if not trials or any(len(tape) != trials for tape in tapes):
        raise ValueError("every tape must supply the same positive number of trials")
    b = 1 + (len(requirements)-1).bit_length()
    circuit = Circuit(input_count+h)
    present = [circuit.fold(8, (i for i in range(input_count) if need >> i & 1), 1)
               for need in requirements]
    counts = sorted_thresholds(circuit, present)
    scale = [counts[0], counts[1], *(counts[1+(1 << (j-2))] for j in range(2, b+1))]

    def responses(seed, j):
        allowed = [[i for i,label in enumerate(labels) if label < 1 << (b-j)]
                   for labels in tapes[seed]]
        flags = [f for group in allowed for f in clip_two(circuit, [present[i] for i in group])]
        unions = [[circuit.fold(14, (present[i] for i in group if named_words[i] >> e & 1), 0)
                   for e in range(output_count)] for group in allowed]
        return flags,unions

    coins = range(input_count, input_count+h)
    outputs = paid_bucket_readout(circuit, scale, coins, trials, output_count, responses)
    return circuit, outputs


def paid_bucket_readout(circuit, scale, coins, trials, output_count, responses):
    """Select one common singleton from positive count and bit responses on fair tape inputs."""
    coins = tuple(coins)
    stride = 2*trials+1
    max_rank = stride*(len(scale)-1+len(coins)) + 2*trials
    reached = [[] for _ in range(max_rank+1)]
    emits = [[[] for _ in range(output_count)] for _ in range(max_rank+1)]
    for seed in range(1 << len(coins)):
        tape_test = circuit.fold(8, (wire for i,wire in enumerate(coins) if seed >> i & 1), 1)
        for j, scale_test in enumerate(scale):
            flags,output_unions = responses(seed,j)
            cumulative = thresholds(circuit, flags)
            without = [thresholds(circuit, flags[:i]+flags[i+1:]) for i in range(len(flags))]
            arm = circuit.gate(8, (tape_test, scale_test))
            start = stride*(j+seed.bit_count())
            for s in range(2*trials+1):
                enabled = circuit.gate(8, (arm, cumulative[s]))
                reached[start+s].append(enabled)
                if s == 0 or s == 2*trials:
                    continue
                first = enabled
                for i, union in enumerate(output_unions):
                    one, two = flags[2*i:2*i+2]
                    # At exact total s, at least s other flags means this one is absent.
                    unique = circuit.fold(8, (first, one, without[2*i+1][s]), 1)
                    for e, value in enumerate(union):
                        emits[start+s][e].append(circuit.gate(8, (unique, value)))
                    skip = circuit.gate(14, (without[2*i][s], two))
                    first = circuit.gate(8, (first, skip))
    threshold = circuit.gate(0, ())
    cumulative_ranks = []
    for group in reversed(reached):
        threshold = circuit.gate(14, (threshold, circuit.fold(14, group, 0)))
        cumulative_ranks.append(threshold)
    exact = rank_indicators(circuit, cumulative_ranks[::-1])
    outputs = [circuit.fold(14, (circuit.gate(8, (flag, circuit.fold(14, layer[e], 0)))
                                 for flag, layer in zip(exact, emits)), 0) for e in range(output_count)]
    return outputs


def positive_native_word(circuit, host, selected):
    """Use one-sided k-subset indicators to supply both rails and every actual private bit."""
    k = host.network.target
    zero = circuit.gate(0, ())
    one = circuit.gate(1, ())
    success = thresholds(circuit, selected)[k]
    wires = [(zero, one)]
    for i, bit in enumerate(selected):
        others = selected[:i]+selected[i+1:]
        wires.append((bit, thresholds(circuit, others)[k]))

    def both(a, b):
        return circuit.gate(8, (a[0], b[0])), circuit.gate(14, (a[1], b[1]))

    def either(a, b):
        return circuit.gate(14, (a[0], b[0])), circuit.gate(8, (a[1], b[1]))

    for a, b, compare in host.network.gates:
        left, right = wires[a], wires[b]
        low = both(left, right)
        same = either(low, both(left[::-1], right[::-1]))
        wires.extend((low, both(left, right[::-1]), both(left[::-1], right), same))
        if compare:
            wires.append(either(left, right))
    slots = [wires[label] for label in host.slot_labels]
    for row, private in zip(host.port_rows, host.private, strict=True):
        ports = [slots[abs(lit)] if lit > 0 else slots[abs(lit)][::-1] for lit in row]
        assert len(slots) == private[0]
        slots.extend((ports[1], ports[2], ports[0]))
    physical = [zero, *(circuit.gate(8, (success, slots[label][0])) for label in host.fields),
                *([zero]*(3*len(host.permissions)))]
    representatives = {}
    for site, label in enumerate(host.fields, 1):
        if label < len(host.slot_labels) and 1 <= host.slot_labels[label] <= len(selected):
            representatives.setdefault(host.slot_labels[label], site)
    return physical, [representatives[i+1] for i in range(len(selected))]
