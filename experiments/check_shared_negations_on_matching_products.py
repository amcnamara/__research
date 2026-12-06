"""Shared NOT gates on products of four promised matching layers."""

from itertools import permutations, product
from random import Random

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter, thresholds
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from kleene_matching_on_partial_permissions import augmenting_matcher
from located_permissions_in_matching_and_clique_circuits import substitute


def dual_rails(circuit, source, positives, negatives):
    """Copy a De Morgan program once, retaining both signs at every shared wire."""
    wires = list(zip(positives, negatives, strict=True))
    assert len(wires) == source.inputs
    for table, parents in source.gates:
        if not parents:
            assert table in (0, 1)
            pair = circuit.gate(table, ()), circuit.gate(1 - table, ())
        elif len(parents) == 1:
            assert table == 1
            yes, no = wires[parents[0]]
            pair = no, yes
        else:
            assert len(parents) == 2 and table in (8, 14)
            dual_table = 14 if table == 8 else 8
            pair = (circuit.gate(table, [wires[w][0] for w in parents]),
                    circuit.gate(dual_table, [wires[w][1] for w in parents]))
        wires.append(pair)
    return wires


def dual_output(circuit, program, positives, negatives):
    source, output = program
    return dual_rails(circuit, source, positives, negatives)[output][0]


def shared_matching_outputs(circuit, blocks, side, low, high):
    """Return all matching bits, sharing the inverter of the high-layer flags."""
    width = side * side
    if not blocks or any(len(block) != width for block in blocks) or not 0 < low < high < width:
        raise ValueError("expected equally sized matrix blocks and two interior layers")
    layers = [thresholds(circuit, block) for block in blocks]
    flags = [events[high] for events in layers]
    inverter, outputs = layer_inverter(len(flags), list(range(len(flags) + 1)))
    low_flags = [substitute(circuit, (inverter, output), flags) for output in outputs]
    matcher = augmenting_matcher(side)
    answers = []
    for block, events, low_flag in zip(blocks, layers, low_flags, strict=True):
        negatives = []
        for i in range(width):
            rest = thresholds(circuit, block[:i] + block[i + 1:])
            low_rail = circuit.gate(8, (low_flag, rest[low]))
            negatives.append(circuit.gate(14, (low_rail, rest[high])))
        interior = dual_output(circuit, matcher, block, negatives)
        answers.append(circuit.gate(14, (events[width], circuit.gate(8, (events[low], interior)))))
    return answers


def median_tree(values, majority):
    if len(values) == 1:
        return values[0]
    if (len(values) + 1) & len(values):
        raise ValueError("expected a tree with 2**s-1 leaves")
    middle = len(values) // 2
    return majority(median_tree(values[:middle], majority),
                    median_tree(values[middle:-1], majority), values[-1])


def program_for(side, count, low, high, indexed):
    width = side * side
    circuit = Circuit(count * width + (count if indexed else 0))
    blocks = [list(range(i * width, (i + 1) * width)) for i in range(count)]
    if indexed:
        selectors = range(count * width, circuit.inputs)
        selected = [circuit.fold(14, (circuit.gate(8, (key, block[e]))
                                      for key, block in zip(selectors, blocks)), 0)
                    for e in range(width)]
        return circuit, shared_matching_outputs(circuit, [selected], side, low, high)
    answers = shared_matching_outputs(circuit, blocks, side, low, high)
    if (count + 1) & count == 0:
        def majority(a, b, c):
            return circuit.fold(14, (circuit.gate(8, pair) for pair in ((a, b), (a, c), (b, c))), 0)
        answers.append(median_tree(answers, majority))
    return circuit, answers


def pack(rows, columns):
    buffers = [bytearray((len(rows) + 7) // 8) for _ in range(columns)]
    for i, row in enumerate(rows):
        while row:
            bit = row & -row
            buffers[bit.bit_length() - 1][i // 8] |= 1 << (i % 8)
            row ^= bit
    return [int.from_bytes(buf, "little") for buf in buffers]


def negations(circuit):
    valid = {0: {0, 1}, 1: {1}, 2: {8, 14}}
    assert all(table in valid[len(parents)] for table, parents in circuit.gates)
    return [circuit.inputs + i for i, (_, parents) in enumerate(circuit.gates) if len(parents) == 1]


def actual_matching_checks():
    rng = Random(78293)
    cases = output_bits = 0
    inventories = []
    for side, low, high, count in ((2, 2, 3, 3), (3, 3, 6, 2), (3, 3, 6, 7), (3, 3, 6, 8)):
        width = side * side
        witnesses = [sum(1 << (side * i + j) for i, j in enumerate(order))
                     for order in permutations(range(side))]
        legal = {word: int(any(word & p == p for p in witnesses)) for word in range(1 << width)
                 if word.bit_count() in (0, low, high, width)}
        words = list(legal)
        if count <= 3:
            samples = list(product(words, repeat=count))
        else:
            samples = [tuple(rng.choices(words, k=count)) for _ in range(1024)]
            samples.extend(product((0, (1 << width) - 1), repeat=count))
        for indexed in (False, True):
            circuit, outputs = program_for(side, count, low, high, indexed)
            assert len(negations(circuit)) == (1 if indexed else count.bit_length())
            inventories.append((side, count, indexed, len(circuit.gates), len(negations(circuit))))
            for start in range(0, len(samples), 512):
                raw = []
                expected = []
                for j, sample in enumerate(samples[start:start + 512], start):
                    row = sum(x << (i * width) for i, x in enumerate(sample))
                    values = [legal[x] for x in sample]
                    if indexed:
                        selector = j % count
                        row |= 1 << (width * count + selector)
                        values = [values[selector]]
                    elif (count + 1) & count == 0:
                        values.append(median_tree(values, lambda a, b, c: int(a + b + c >= 2)))
                    raw.append(row)
                    expected.append(sum(bit << i for i, bit in enumerate(values)))
                actual = circuit.evaluate(pack(raw, circuit.inputs), (1 << len(raw)) - 1)
                assert [actual[w] for w in outputs] == pack(expected, len(outputs))
                cases += len(raw)
                output_bits += len(raw) * len(outputs)
    return cases, output_bits, inventories


def chain_restrictions():
    rng = Random(91271)
    profiles = intervals = interiors = sharp = 0
    for count in range(1, 13):
        width = 3
        full = (1 << width) - 1
        corners = [(1 << (i * width)) - 1 for i in range(count + 1)]
        interior = [corners[i] | (w << (width * i)) for i in range(count) for w in range(full + 1)]
        rows = corners + interior
        universe = (1 << len(rows)) - 1
        for budget in range(count.bit_length()):
            for trial in range(12):
                circuit = Circuit(count * width)
                if trial == 0 and budget:
                    active = (1 << budget) - 1
                    inverter, outputs = layer_inverter(active, list(range(active + 1)))
                    flags = [width * i for i in range(active)]
                    substitute(circuit, (inverter, outputs[0]), flags)
                else:
                    for level in range(budget + 1):
                        for _ in range(14):
                            length = circuit.inputs + len(circuit.gates)
                            circuit.gate(rng.choice((8, 14)), (rng.randrange(length), rng.randrange(length)))
                        if level < budget:
                            circuit.gate(1, (circuit.inputs + len(circuit.gates) - 1,))
                values = circuit.evaluate(pack(rows, circuit.inputs), universe)
                gates = negations(circuit)
                signature = [tuple(values[g] >> i & 1 for g in gates) for i in range(len(rows))]
                changes = 0
                for i in range(count):
                    assert signature[i] >= signature[i + 1]
                    if signature[i] != signature[i + 1]:
                        changes += 1
                        continue
                    begin = len(corners) + i * (full + 1)
                    assert all(s == signature[i] for s in signature[begin:begin + full + 1])
                    intervals += 1
                    interiors += full + 1
                assert changes <= (1 << len(gates)) - 1 < count
                if trial == 0:
                    assert changes == (1 << budget) - 1
                    sharp += 1
                profiles += len(corners)
    return profiles, intervals, interiors, sharp


def theorem_layers():
    side, count, width = 8, 3, 64
    full = (1 << width) - 1
    diagonal = sum(1 << (side * i + i) for i in range(side))
    row = (1 << side) - 1
    graphs = [0, diagonal, row, full ^ diagonal, full ^ row, full]
    matchings = [sum(1 << (side * i + j) for i, j in enumerate(order))
                 for order in permutations(range(side))]
    truth = [int(any(p & graph == p for p in matchings)) for graph in graphs]
    assert truth == [0, 1, 0, 1, 0, 1]
    samples = list(product(range(len(graphs)), repeat=count))
    raw = [sum(graphs[k] << (width * i) for i, k in enumerate(sample)) for sample in samples]
    circuit, outputs = program_for(side, count, 8, 56, indexed=False)
    assert len(negations(circuit)) == 2
    values = circuit.evaluate(pack(raw, circuit.inputs), (1 << len(raw)) - 1)
    expected = []
    for sample in samples:
        bits = [truth[i] for i in sample]
        expected.append(sum(b << i for i, b in enumerate(bits)) + (int(sum(bits) >= 2) << count))
    assert [values[w] for w in outputs] == pack(expected, count + 1)
    return len(samples), len(matchings), len(circuit.gates)


def scalar_first_gate():
    """Pin the first NOT of a real scalar circuit in each disagreement direction."""
    rng = Random(67129)
    side, width = 3, 9
    full = (1 << width) - 1
    legal = [x for x in range(full + 1) if x.bit_count() in (0, 3, 6, width)]
    witnesses = [sum(1 << (side * i + j) for i, j in enumerate(p)) for p in permutations(range(side))]
    match = {x: int(any(p & x == p for p in witnesses)) for x in legal}
    directions = [0, 0]
    tested = 0
    for count in (3, 7):
        circuit, outputs = program_for(side, count, 3, 6, indexed=False)
        first = negations(circuit)[0]
        half = count // 2

        def encode(blocks):
            return sum(x << (i * width) for i, x in enumerate(blocks))

        face = [encode([full] * half + [0] * half + [z]) for z in legal]
        anchor = circuit.evaluate(pack(face, circuit.inputs), (1 << len(face)) - 1)
        for h in (0, 1):
            # first is the *output* of the NOT, so disagreement of its input with h gives first=h.
            z = next(z for i, z in enumerate(legal) if match[z] == h and (anchor[first] >> i & 1) == h)
            free = [[x] for x in legal] if half == 1 else [rng.choices(legal, k=half) for _ in range(512)]
            words = [encode(active + [0] * half + [z] if h else [full] * half + active + [z])
                     for active in free]
            universe = (1 << len(words)) - 1
            got = circuit.evaluate(pack(words, circuit.inputs), universe)
            assert got[first] == (universe if h else 0)
            truth = [median_tree([match[x] for x in active], lambda a, b, c: int(a + b + c >= 2))
                     for active in free]
            assert got[outputs[-1]] == pack(truth, 1)[0]
            directions[h] += 1
            tested += len(words)
    return directions, tested


if __name__ == "__main__":
    print("four-layer graph inputs, matching/readout bits and circuit inventories", actual_matching_checks())
    print("eight-by-eight triple inputs, permutations and gates", theorem_layers())
    print("corner profiles, stable blocks, interior profiles and sharp change counts", chain_restrictions())
    print("first-NOT disagreements by direction and preserved scalar restrictions", scalar_first_gate())
