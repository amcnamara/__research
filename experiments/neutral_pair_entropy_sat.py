"""A fixed matching of opposed physical parities and disjoint small gates with a SAT-dependent count."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations, product

from sampling_zero_valid_physical_parity_tables import table_index


def accepts(tables, word):
    return all(mask >> table_index(scope, word) & 1 for scope, mask in tables)


def shifted_mask(mask, width, shift):
    return sum(1 << (p ^ shift) for p in range(1 << width) if mask >> p & 1)


@dataclass(frozen=True)
class OpposedRounds:
    wire_signals: tuple
    logical_tables: tuple
    gate_tables: tuple

    @property
    def width(self):
        return 2*len(self.wire_signals)

    def expand(self, logical):
        # The first member of each physical pair carries the wire. Its mate carries the complement.
        return sum((1 if logical >> signal & 1 else 2) << (2*i)
                   for i, signal in enumerate(self.wire_signals))

    def matching_accepts(self, physical):
        return (0 <= physical < 1 << self.width
                and all(((physical >> (2*i)) & 3) in (1, 2) for i in range(len(self.wire_signals))))

    def named_rounds(self, path_edges):
        if len(path_edges) != self.width:
            raise ValueError("supply one printed parent pair for each physical path edge")
        opposed = [((path_edges[i], path_edges[i+1]), ((0, 1), (1, 0))) for i in range(0, self.width, 2)]
        gates = [(tuple(path_edges[e] for e in scope),
                  tuple(p for i, p in enumerate(product((0, 1), repeat=len(scope))) if mask >> i & 1))
                 for scope, mask in self.gate_tables]
        return opposed, gates


def opposed_rounds(tables):
    """Split every occurrence into a wire; the first wire must carry logical signal zero."""
    tables = tuple((tuple(scope), mask) for scope, mask in tables)
    occurrences = {}
    for row, (scope, mask) in enumerate(tables):
        if not 1 <= len(scope) <= 3 or mask < 0 or mask.bit_length() > 1 << len(scope):
            raise ValueError("each gate needs a truth table on one to three ports")
        for pos, signal in enumerate(scope):
            if not isinstance(signal, int) or signal < 0:
                raise ValueError("logical signal names must be nonnegative integers")
            occurrences.setdefault(signal, []).append((row, pos))
    if 0 not in occurrences:
        raise ValueError("the first logical signal must occur")
    wires = []
    assigned = [[None]*len(scope) for scope, _ in tables]
    splitters = []
    for signal, entries in sorted(occurrences.items()):
        leaves = deque()
        for row, pos in entries:
            wire = len(wires)
            wires.append(signal)
            assigned[row][pos] = wire
            leaves.append(wire)
        while len(leaves) > 3:
            left, right = leaves.popleft(), leaves.popleft()
            internal = len(wires)
            wires.append(signal)
            splitters.append(((left, right, internal), 129))
            leaves.append(internal)
        if len(leaves) >= 2:
            splitters.append((tuple(leaves), 9 if len(leaves) == 2 else 129))
    connector_tables = [(tuple(w), mask) for w, (_, mask) in zip(assigned, tables)] + splitters
    used = [0]*len(wires)
    raw = []
    for scope, mask in connector_tables:
        ports, shift = [], 0
        for wire in scope:
            endpoint = used[wire]
            assert endpoint in (0, 1)
            used[wire] += 1
            ports.append(2*wire+endpoint)
            shift = 2*shift+endpoint
        raw.append((tuple(ports), shifted_mask(mask, len(scope), shift)))
    return OpposedRounds(tuple(wires), tables, tuple(raw))


@dataclass(frozen=True)
class NeutralSAT:
    clauses: tuple
    enabled: tuple
    variables: tuple
    occurrence_bits: tuple
    middle_bits: tuple
    baseline_bits: tuple
    reward_bits: tuple
    rounds: OpposedRounds

    def logical_word(self, switch, active, assignment, baseline=0, rewards=0):
        """Fill the literal and OR wires; an unsatisfied input can fail a final gate."""
        if switch not in (0, 1) or active not in (0, 1):
            raise ValueError("the two control bits must be Boolean")
        if not 0 <= baseline < 1 << len(self.baseline_bits) or not 0 <= rewards < 1 << len(self.reward_bits):
            raise ValueError("bonus choices exceed their pools")
        word = switch | (active << 1)
        for i, v in enumerate(self.variables, 2):
            if active and assignment[v]:
                word |= 1 << i
        for clause, bits, middle in zip(self.clauses, self.occurrence_bits, self.middle_bits):
            truth = [int(bool(active) and bool(assignment[abs(lit)]) == (lit > 0)) for lit in clause]
            word |= sum(b << i for b, i in zip(truth, bits))
            word |= (truth[0] | truth[1]) << middle
        for choices, sites in ((baseline, self.baseline_bits), (rewards, self.reward_bits)):
            word |= sum(((choices >> pos) & 1) << i for pos, i in enumerate(sites))
        return word

    def witnesses(self):
        return self.rounds.expand(self.logical_word(0, 0, {})), self.rounds.expand(self.logical_word(1, 0, {}))


def compile_neutral_sat(clauses, *, enabled=None, pools=None):
    """A clause slot has three signed literals. The default pools certify the original-strength readout."""
    clauses = tuple(tuple(row) for row in clauses)
    if any(len(row) != 3 or any(not isinstance(lit, int) or not lit for lit in row) for row in clauses):
        raise ValueError("each slot needs three nonzero signed variable IDs")
    flags = (True,)*len(clauses) if enabled is None else tuple(enabled)
    if len(flags) != len(clauses):
        raise ValueError("supply one activation flag per clause slot")
    p = 5*len(clauses)+4
    p, q = (p, 2*p) if pools is None else pools
    if min(p, q) < 0:
        raise ValueError("bonus pool lengths must be nonnegative")
    variables = tuple(sorted({abs(lit) for row in clauses for lit in row}))
    source_bit = {v: i for i, v in enumerate(variables, 2)}
    cursor = len(variables)+2
    # (switch, active) permits the dummy and the baseline even for an unsatisfiable source.
    tables = [((0, 1), 13)]
    occurrence_bits, middle_bits = [], []
    for clause, enforce in zip(clauses, flags):
        bits = tuple(range(cursor, cursor+3))
        middle = cursor+3
        cursor += 4
        occurrence_bits.append(bits)
        middle_bits.append(middle)
        for lit, bit in zip(clause, bits):
            tables.append(((1, source_bit[abs(lit)], bit), 145 if lit > 0 else 97))
        tables.append(((bits[0], bits[1], middle), 169))
        # With enforcement the second OR equals active. With a disabled slot only the all-zero
        # inactive history is needed, and active=1 permits all input combinations.
        tables.append(((middle, bits[2], 1), 169 if enforce else 171))
    baseline_bits = tuple(range(cursor, cursor+p))
    reward_bits = tuple(range(cursor+p, cursor+p+q))
    tables.extend(((0, b), 7) for b in baseline_bits)
    tables.extend(((1, b), 13) for b in reward_bits)
    return NeutralSAT(clauses, flags, variables, tuple(occurrence_bits), tuple(middle_bits),
                      baseline_bits, reward_bits, opposed_rounds(tables))


def signed_clause_bank(n, active):
    """A fixed list of all signed proper ternary clauses on n variables; only final masks vary."""
    if n < 3:
        raise ValueError("the proper ternary bank needs at least three variables")
    def ordered(clause):
        return tuple(sorted(clause, key=abs))
    wanted = {ordered(row) for row in active}
    slots = tuple(tuple(v*b for v, b in zip(triple, signs))
                  for triple in combinations(range(1, n+1), 3) for signs in product((-1, 1), repeat=3))
    if not wanted.issubset(slots):
        raise ValueError("an active clause is missing from the proper bank")
    return compile_neutral_sat(slots, enabled=[row in wanted for row in slots])
