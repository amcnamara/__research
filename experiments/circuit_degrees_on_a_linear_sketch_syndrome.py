"""Globally correct parity circuits optimized on one specified binary sketch fiber."""

from itertools import product


def positions(mask):
    return [bit for bit in range(mask.bit_length()) if mask >> bit & 1]


def span(rows):
    space = {0}
    for row in rows:
        if row not in space:
            space.update([word ^ row for word in space])
    return space


def generation_weight(space, requested):
    """Exact small-code oracle for the least weight cutoff generating the outputs."""
    cutoffs = sorted({v.bit_count() for v in space})
    for cutoff in cutoffs:
        if set(requested) <= span(v for v in space if v.bit_count() <= cutoff):
            return cutoff
    raise ValueError("requested parity outside sketch")


class Circuit:
    """Acyclic Boolean gates addressed after the inputs. Truth tables use little-endian rows."""

    def __init__(self, inputs):
        self.inputs = inputs
        self.gates = []
        self.labels = {}

    def gate(self, table, parents):
        key = (table, tuple(parents))
        if key not in self.labels:
            self.labels[key] = self.inputs + len(self.gates)
            self.gates.append(key)
        return self.labels[key]

    def fold(self, table, wires, identity):
        wires = iter(wires)
        first = next(wires, None)
        if first is None:
            return self.gate(identity, ())
        for other in wires:
            first = self.gate(table, (first, other))
        return first

    def xor(self, parents):
        parents = tuple(parents)
        table = sum((j.bit_count() & 1) << j for j in range(1 << len(parents)))
        return self.gate(table, parents)

    def evaluate(self, inputs, universe):
        """Each bit position is an independently supplied complete input."""
        assert len(inputs) == self.inputs
        values = list(inputs)
        for table, parents in self.gates:
            arguments = [values[j] for j in parents]
            output = 0
            for pattern in positions(table):
                cell = universe
                for j, arg in enumerate(arguments):
                    cell &= arg if pattern >> j & 1 else universe ^ arg
                output |= cell
            values.append(output)
        return values

    def definition_rows(self):
        """Ordinary signed, one-based CNF for every wire, with a row per input pattern."""
        for offset, (table, parents) in enumerate(self.gates):
            child = self.inputs + offset + 1
            for pattern in range(1 << len(parents)):
                guard = [-(j+1) if pattern >> i & 1 else j+1 for i, j in enumerate(parents)]
                yield (*guard, child if table >> pattern & 1 else -child)


def short_xor(circuit, row, arity, budget):
    """Compute the parity globally. On a fixed row syndrome the wide prefix equals its tail up to sign."""
    sites = positions(row)
    assert 0 < len(sites) <= (arity+1)*budget
    blocks = [circuit.fold(6, sites[j:j+budget], 0) for j in range(0, len(sites), budget)]
    if len(blocks) <= arity:
        return circuit.xor(blocks)
    return circuit.xor((circuit.xor(blocks[:-1]), blocks[-1]))


def weight_layer(circuit, inputs, target):
    """One-hot streaming counter for an exact Hamming weight, built out of binary gates."""
    zero = circuit.gate(0, ())
    state = [circuit.gate(1, ())] + [zero]*target
    for bit in inputs:
        opposite = circuit.gate(1, (bit,))
        next_state = []
        for j, old in enumerate(state):
            stay = circuit.gate(8, (opposite, old))
            advance = circuit.gate(8, (bit, state[j-1] if j else zero))
            next_state.append(circuit.gate(14, (stay, advance)))
        state = next_state
    return state[target]


def middle_parity(circuit, variables, arity, layer, count, syndrome):
    """Print a parity circuit cheap on the selected syndrome, padding the last block with zeros.

    For an odd prime p and layer=p**j-1, each 2*layer-input middle test has
    global degree layer modulo p. Each of the arity parents ANDs count such tests.
    """
    block_length = 2*layer
    assert arity >= 2 and count >= 2 and 0 < len(variables) <= arity*count*block_length
    variables = list(variables) + [circuit.gate(0, ())]*(arity*count*block_length-len(variables))
    block_parents = []
    for start in range(0, len(variables), count*block_length):
        choices = []
        for j in range(count):
            begin = start+j*block_length
            bits = variables[begin:begin+block_length]
            prefix = []
            for length in range(block_length+1):
                flipped = [circuit.gate(1, (v,)) for v in bits[:length]] + bits[length:]
                prefix.append(weight_layer(circuit, flipped, layer))
            choices.append(prefix)
        parents = []
        for lengths in product(range(block_length+1), repeat=count):
            test = circuit.fold(8, (options[t] for options, t in zip(choices, lengths)), 1)
            # A successful test fixes original parity to sum(lengths)+count*layer modulo two.
            parents.append((test, (sum(lengths)+count*layer) & 1))
        block_parents.append(parents)
    flags = []
    and_table = 1 << ((1 << arity)-1)
    for selected in product(*block_parents):
        if sum(parity for _, parity in selected) % 2 != syndrome:
            flags.append(circuit.gate(and_table, (wire for wire, _ in selected)))
    wrong = circuit.fold(14, flags, 0)
    output = circuit.gate(1, (wrong,)) if syndrome else wrong
    return output, flags, block_parents
