"""Canonical multilinear lifts of strict two-state decisions, including bounded early exits."""

from dataclasses import dataclass
from functools import lru_cache

from compressing_native_right_extension_messages import reduce_equations
from pinned_gate_sign_cnf import PinnedGateCNF


class ArithmeticCircuit:
    """A division-free straight-line circuit with integral constants zero and one."""
    def __init__(self, sites):
        self.sites = sites
        self.nodes = [('constant', 0, 0), ('constant', 1, 0)]
        self.inputs = [self._append('input', i, 0) for i in range(sites)]
        self.memo = {}

    def _append(self, op, left, right):
        self.nodes.append((op, left, right))
        return len(self.nodes)-1

    def gate(self, op, left, right):
        if op == '+' and (left == 0 or right == 0):
            return right if left == 0 else left
        if op == '-' and (left == right or right == 0):
            return 0 if left == right else left
        if op == '*':
            if 0 in (left, right):
                return 0
            if 1 in (left, right):
                return right if left == 1 else left
        if op in ('+', '*') and left > right:
            left, right = right, left
        key = (op, left, right)
        if key not in self.memo:
            self.memo[key] = self._append(*key)
        return self.memo[key]

    def evaluate(self, output, point, prime=None):
        if len(point) != self.sites:
            raise ValueError("wrong evaluation dimension")
        values = []
        for op, left, right in self.nodes:
            if op == 'constant':
                val = left
            elif op == 'input':
                val = point[left]
            elif op == '+':
                val = values[left]+values[right]
            elif op == '-':
                val = values[left]-values[right]
            else:
                val = values[left]*values[right]
            values.append(val % prime if prime else val)
        return values[output]


@dataclass(frozen=True)
class Component:
    sites: int
    offsets: int
    merge: tuple = ()


class SignedForest:
    """Signed components, with a final reference site pinned to zero."""
    def __init__(self, sites):
        self.sites = sites
        self.catalog = [Component(1 << i, 0) for i in range(sites+1)]
        self.live = set(range(sites+1))
        self.owner = list(range(sites+1))

    def relation(self, mask, rhs):
        """Return True/False if forced, otherwise the roots and their required difference."""
        if not mask:
            return rhs == 0
        first_bit = mask & -mask
        i = first_bit.bit_length()-1
        rest = mask ^ first_bit
        if rest & (rest-1):
            raise ValueError("a signed-forest equation uses at most two names")
        j = rest.bit_length()-1 if rest else self.sites
        left, right = self.owner[i], self.owner[j]
        flip = rhs ^ (self.catalog[left].offsets >> i & 1) ^ (self.catalog[right].offsets >> j & 1)
        if left == right:
            return flip == 0
        return left, right, flip

    def merge(self, left, right, flip, permanent):
        a, b = self.catalog[left], self.catalog[right]
        sites = a.sites | b.sites
        offsets = a.offsets | (b.offsets ^ (b.sites if flip else 0))
        index = len(self.catalog)
        self.catalog.append(Component(sites, offsets, (left, right, flip)))
        if permanent:
            self.live.difference_update((left, right))
            self.live.add(index)
            remaining = sites
            while remaining:
                bit = remaining & -remaining
                self.owner[bit.bit_length()-1] = index
                remaining ^= bit
        return index

    def orientation_weights(self, circuit):
        factors = [(circuit.gate('-', 1, x), x) for x in circuit.inputs]+[(1, 0)]
        for comp in self.catalog[self.sites+1:]:
            left, right, flip = comp.merge
            factors.append(tuple(circuit.gate('*', factors[left][b], factors[right][b ^ flip])
                                 for b in (0, 1)))
        return factors


@dataclass(frozen=True)
class Piece:
    components: tuple
    equations: tuple
    parity: int
    constant: int


def _unary(node):
    site, low, high = node
    return (1 << site if low != high else 0), low


def _check(sites, program, exits):
    if type(sites) is not int or sites < 1:
        raise ValueError("expected at least one input site")
    for layer in program:
        if len(layer) != 2:
            raise ValueError("each layer requires two live states")
        for site, low, high in layer:
            if not 0 <= site < sites or min(low, high) < 0 or max(low, high) > (3 if exits else 1):
                raise ValueError("invalid site or transition")


def decision(sites, program, word, start=0):
    if not 0 <= word < 1 << sites or start not in (0, 1):
        raise ValueError("invalid input or starting state")
    state = start
    for layer in program:
        site, low, high = layer[state]
        state = high if word >> site & 1 else low
        if state >= 2:
            return state-2
    return state


def strict_pieces(sites, program, start=0):
    """Partition the cube into at most n+1 graph-constrained affine readouts."""
    _check(sites, program, False)
    if start not in (0, 1):
        raise ValueError("invalid starting state")
    forest = SignedForest(sites)
    equations = []
    pieces = []
    tail, offset = 0, 0
    for layer in reversed(program):
        low_mask, low_bit = _unary(layer[0])
        high_mask, high_bit = _unary(layer[1])
        mask, rhs = low_mask ^ high_mask, 1 ^ low_bit ^ high_bit
        tail ^= low_mask
        offset ^= low_bit
        relation = forest.relation(mask, rhs)
        if relation is True:
            continue
        if relation is False:
            pieces.append(Piece(tuple(sorted(forest.live)), tuple(equations), tail, offset))
            return forest, tuple(pieces)
        left, right, flip = relation
        failed = forest.merge(left, right, flip ^ 1, permanent=False)
        live = (forest.live-{left, right}) | {failed}
        pieces.append(Piece(tuple(sorted(live)), tuple(equations+[(mask, rhs ^ 1)]), tail, offset))
        forest.merge(left, right, flip, permanent=True)
        equations.append((mask, rhs))
    pieces.append(Piece(tuple(sorted(forest.live)), tuple(equations), tail, offset ^ start))
    return forest, tuple(pieces)


def _convolve(circuit, a, b):
    def term(i, j):
        return circuit.gate('*', a[i], b[j])
    return circuit.gate('+', term(0, 0), term(1, 1)), circuit.gate('+', term(0, 1), term(1, 0))


def strict_lift(sites, program, start=0):
    """Return an actual O(n²/log(2+n)) arithmetic circuit, independent of program length."""
    forest, pieces = strict_pieces(sites, program, start)
    circuit = ArithmeticCircuit(sites)
    weights = forest.orientation_weights(circuit)
    options = [((1, 0), (circuit.gate('+', a, b), 0), (a, b)) for a, b in weights]
    block = 1
    while 3**(block+1) <= sites+1:
        block += 1

    @lru_cache(None)
    def block_product(first, choices):
        if not choices:
            return 1, 0
        tail = options[first+len(choices)-1][choices[-1]]
        return _convolve(circuit, block_product(first, choices[:-1]), tail)

    result = 0
    for piece in pieces:
        choices = [0]*len(weights)
        target = 1 ^ piece.constant
        for j in piece.components:
            comp = forest.catalog[j]
            target ^= (piece.parity & comp.offsets).bit_count() & 1
            choices[j] = 1+((piece.parity & comp.sites).bit_count() & 1)
        pair = (1, 0)
        for i in range(0, len(choices), block):
            part = block_product(i, tuple(choices[i:i+block]))
            pair = _convolve(circuit, pair, part)
        result = circuit.gate('+', result, pair[target])
    return circuit, result


def _stratum_lift(circuit, equalities, parities):
    forest = SignedForest(circuit.sites)
    for mask, rhs in equalities:
        r = forest.relation(mask, rhs)
        if r is False:
            return 0
        if r is not True:
            forest.merge(*r, permanent=True)
    weights = forest.orientation_weights(circuit)
    parities = reduce_equations(parities)
    if parities is None:
        return 0
    target = sum(rhs << i for i, (_, rhs) in enumerate(parities))
    distribution = [1]+[0]*((1 << len(parities))-1)
    for j in sorted(forest.live):
        comp = forest.catalog[j]
        change = 0
        for i, (mask, _) in enumerate(parities):
            target ^= ((mask & comp.offsets).bit_count() & 1) << i
            change |= ((mask & comp.sites).bit_count() & 1) << i
        low, high = weights[j]
        distribution = [circuit.gate('+', circuit.gate('*', p, low),
                                    circuit.gate('*', distribution[s ^ change], high))
                        for s, p in enumerate(distribution)]
    return distribution[target]


def early_exit_strata(sites, program, start=0):
    """Yield the nonempty accepting transcripts as graph equations and output parities."""
    _check(sites, program, True)
    if start not in (0, 1):
        raise ValueError("invalid starting state")
    segments = []
    first = 0
    for i, layer in enumerate(program):
        if any(max(node[1:]) >= 2 for node in layer):
            segments.append((program[first:i], layer))
            first = i+1
    segments.append((program[first:], None))

    @lru_cache(None)
    def pieces(stage, state):
        return strict_pieces(sites, segments[stage][0], state)[1]

    pending = [(0, start, (), ())]
    while pending:
        stage, state, equalities, parities = pending.pop()
        exceptional = segments[stage][1]
        for piece in pieces(stage, state):
            graph = equalities+piece.equations
            for end in ((1,) if exceptional is None else (0, 1)):
                conditions = parities+((piece.parity, end ^ piece.constant),)
                if reduce_equations(graph+conditions) is None:
                    continue
                if exceptional is None:
                    yield graph, conditions
                    continue
                site, low, high = exceptional[end]
                choices = ((low, ()),) if low == high else (
                    (low, ((1 << site, 0),)), (high, ((1 << site, 1),)))
                for output, extra in choices:
                    if output == 2:
                        continue
                    subgraph = graph+extra
                    if extra and reduce_equations(subgraph+conditions) is None:
                        continue
                    if output == 3:
                        yield subgraph, conditions
                    else:
                        pending.append((stage+1, output, subgraph, conditions))


def early_exit_lift(sites, program, start=0):
    """Compile two live states with early exits. State 2 rejects and state 3 accepts."""
    if all(max(low, high) < 2 for layer in program for _, low, high in layer):
        return strict_lift(sites, program, start)
    circuit = ArithmeticCircuit(sites)
    total = 0
    for graph, parities in early_exit_strata(sites, program, start):
        total = circuit.gate('+', total, _stratum_lift(circuit, graph, parities))
    return circuit, total


def cnf_scan(rows, early=False):
    """Read each occurrence once, starting at state one, which also accepts at the end."""
    program = []
    for row in rows:
        if not row:
            raise ValueError("an empty clause has the constant-zero decision")
        for i, literal in enumerate(row):
            if not literal:
                raise ValueError("literal names start at one")
            transitions = []
            for state in range(2 if early else 3):
                def next_state(bit):
                    if state == 2:
                        return 2
                    satisfied = state == 0 or bit == int(literal > 0)
                    if i+1 == len(row):
                        return 1 if satisfied else 2
                    return int(not satisfied)
                transitions.append((abs(literal)-1, next_state(0), next_state(1)))
            program.append(tuple(transitions))
    return tuple(program)


def two_register_cnf(sites, rows):
    """An ordinary polynomial circuit whose values on the cube are the CNF."""
    circuit = ArithmeticCircuit(sites)
    total = 1
    for row in rows:
        failed = total
        for literal in row:
            if not 1 <= abs(literal) <= sites:
                raise ValueError("invalid literal")
            variable = circuit.inputs[abs(literal)-1]
            false_weight = circuit.gate('-', 1, variable) if literal > 0 else variable
            failed = circuit.gate('*', failed, false_weight)
        total = circuit.gate('-', total, failed)
    return circuit, total


def reversible_pair_sum(pairs, modulus):
    """Apply two controlled reflections twice, adding 2 per occupied pair modulo modulus."""
    if pairs < 0 or modulus < 2:
        raise ValueError("invalid number of pairs or states")
    program = []
    for i in range(pairs):
        reflections = [tuple((2*i+t, state, (t-state) % modulus) for state in range(modulus))
                       for t in (0, 1)]
        program.extend(reflections*2)
    return tuple(program)


def cnf_sign_restriction(sites, rows, word):
    """One changing sign per input; fixed width-at-most-three rows padded to proper triples."""
    circuit = PinnedGateCNF(sites, word)
    pads = (circuit.pad, circuit.second, circuit.second+1)
    for row in rows:
        if len(row) > 3 or len({abs(v) for v in row}) != len(row) or any(not 1 <= abs(v) <= sites for v in row):
            raise ValueError("expected distinct input names per clause")
        circuit.rows.append(tuple(row)+pads[:3-len(row)])
    return circuit.finish()
