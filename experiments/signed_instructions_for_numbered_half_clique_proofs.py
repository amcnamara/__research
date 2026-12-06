"""Run signed instruction batches and backtrace their chosen native half-clique proof."""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations

from check_residue_and_shared_inverters_on_clique_permissions import layer_inverter, thresholds
from check_shared_negations_on_matching_products import dual_rails
from circuit_degrees_on_a_linear_sketch_syndrome import Circuit
from coloring_certificates_on_numbered_half_clique_clauses import (
    ColorArm, NativeCertificate, proof_for_color_plan,
)
from interpolating_two_native_parity_computations import Proof
from kleene_matching_on_partial_permissions import augmenting_matcher
from width_three_consequences_of_numbered_clique_panels import NumberedCliqueInput


def batch_inverter(size, budgets):
    """Output complements after splitting the feasible Hamming weights by each batch."""
    budgets = tuple(budgets)
    if size < 1 or any(b < 1 for b in budgets):
        raise ValueError("expected a positive input size and positive batch sizes")
    if budgets == (1,) * size.bit_length():
        circuit, outputs = layer_inverter(size, list(range(size+1)))
        batches = tuple((i,) for i, (table, parents) in enumerate(circuit.gates, size)
                        if table == 1 and len(parents) == 1)
        return circuit, outputs, batches
    circuit = Circuit(size)
    coords = list(range(size))
    levels = thresholds(circuit, coords)
    intervals = [(0, size+1, levels[0])]
    batches = []
    for budget in budgets:
        splits = []
        for lo, hi, flag in intervals:
            parts = min(budget+1, hi-lo)
            cuts = [lo + (hi-lo)*j//parts for j in range(1, parts)]
            splits.append((lo, hi, flag, cuts))
        width = max(len(cuts) for _, _, _, cuts in splits)
        if not width:
            break
        tests = [circuit.fold(14, (circuit.gate(8, (flag, levels[cuts[j]]))
                                   for _, _, flag, cuts in splits if j < len(cuts)), 0)
                 for j in range(width)]
        inverse = [circuit.gate(1, (test,)) for test in tests]
        batches.append(tuple(inverse))
        intervals = []
        for lo, hi, flag, cuts in splits:
            bounds = [lo, *cuts, hi]
            for j, (a, b) in enumerate(zip(bounds, bounds[1:])):
                enabled = [flag]
                if j:
                    enabled.append(tests[j-1])
                if j < len(cuts):
                    enabled.append(inverse[j])
                intervals.append((a, b, circuit.fold(8, enabled, 1)))
    if any(hi != lo+1 for lo, hi, _ in intervals):
        raise ValueError("the schedule leaves distinct weights in the same interval")
    outputs = []
    for i in coords:
        rest = thresholds(circuit, coords[:i] + coords[i+1:])
        outputs.append(circuit.fold(14, (circuit.gate(8, (flag, rest[lo]))
                                         for lo, _, flag in intervals), 0))
    return circuit, outputs, tuple(batches)


class SignedUnits:
    """One truth constant and definitional signed bits with pure resolution unit proofs."""

    def __init__(self, truth):
        self.truth = truth
        self.anchor = truth+1
        self.proof = Proof((), ())
        self.true_line = self.proof.add((truth,), "A")
        self.definitions = [(self.anchor, "or", truth, truth)]
        row = self.proof.add((self.anchor, -truth), "A")
        self.anchor_line = self.proof.resolve(self.true_line, row, truth)
        self.events = []

    def inverted(self, bit):
        output = self.truth+len(self.definitions)+1
        literal = -self.anchor if bit else self.anchor
        self.definitions.append((output, "and", self.truth, literal))
        if bit:
            row = self.proof.add((-output, literal), "A")
            line = self.proof.resolve(self.anchor_line, row, self.anchor)
        else:
            row = self.proof.add((output, -self.truth, -literal), "A")
            first = self.proof.resolve(self.true_line, row, self.truth)
            line = self.proof.resolve(self.anchor_line, first, self.anchor)
        self.events.append((bit, output, line))
        unit = self.proof.steps[line].clause
        assert unit in (frozenset((output,)), frozenset((-output,)))
        return int(output in unit)


def run_inverter(bits, budgets, truth):
    """Every logical NOT in the reference network is executed as a signed definition."""
    if any(bit not in (0, 1) for bit in bits):
        raise ValueError("the mask must contain Boolean permission bits")
    circuit, outputs, batches = batch_inverter(len(bits), budgets)
    signs = SignedUnits(truth)
    values = list(bits)
    calls = {}
    for i, (table, parents) in enumerate(circuit.gates, len(bits)):
        if not parents and table in (0, 1):
            value = table
        elif len(parents) == 1 and table == 1:
            calls[i] = len(signs.events)
            value = signs.inverted(values[parents[0]])
        elif table == 8 and len(parents) == 2:
            value = values[parents[0]] & values[parents[1]]
        elif table == 14 and len(parents) == 2:
            value = values[parents[0]] | values[parents[1]]
        else:
            raise ValueError("unexpected source gate")
        values.append(value)
    assert {i for batch in batches for i in batch} == set(calls)
    events = tuple(tuple(calls[i] for i in batch) for batch in batches)
    return tuple(values[i] for i in outputs), signs, events


@lru_cache(maxsize=8)
def matching_enable_circuit(side):
    """Compile all matching incidences on paired source rails, with arbitrary shared fanout."""
    source, outputs = augmenting_matcher(side, return_witness=True)
    size = side*side
    program = Circuit(2*size)
    pairs = dual_rails(program, source, range(size), range(size, 2*size))
    return program, tuple(pairs[out][0] for out in outputs)


def dual_rail_matching(side, present, absent):
    program, outputs = matching_enable_circuit(side)
    values = program.evaluate([*present, *absent], 1)
    return tuple(divmod(j, side) for j, out in enumerate(outputs) if values[out])


def insert_transcript(native, signs):
    """Put the actual feedback proofs first; shift all later fresh gates beyond them."""
    truth = signs.truth
    assert native.truth == truth
    offset = len(signs.definitions)

    def name(literal):
        if literal > truth:
            return literal+offset
        if literal < -truth:
            return literal-offset
        return literal

    proof = Proof((), ())
    proof.steps = signs.proof.steps.copy()
    before = len(proof.steps)
    for step in native.proof.steps:
        proof.add((name(lit) for lit in step.clause), step.rule,
                  tuple(i+before for i in step.parents), name(step.pivot))
    definitions = [*signs.definitions,
                   *((name(v), op, name(a), name(b)) for v, op, a, b in native.definitions)]
    return NativeCertificate(native.plan, native.variables, truth, tuple(definitions),
                             proof, before+native.root)


@dataclass
class InstructionResult:
    missing: tuple
    opposite: tuple
    matching: tuple
    signs: SignedUnits
    batches: tuple
    proof: NativeCertificate | None
    clique: tuple
    word: bytearray | None


def numbered_instruction_result(printed, budgets=None):
    """Read the fixed public shores from signed ternaries and produce the selected proof or word."""
    data = NumberedCliqueInput(printed)
    side = data.n//2-1
    missing = []
    for j, ((a, b), on) in enumerate(zip(combinations(range(data.n), 2), data.graph, strict=True)):
        if a < side <= b < 2*side:
            # The variable circuit input is the presence of the denied form.
            private = len(data.host.fields) + 3*j + 1
            denied = (-data.host.permissions[j], private, private+1)
            missing.append(int(data.pack(denied) in data.keys))
            continue
        if on != int(b < 2*side):
            raise ValueError("the graph differs from the fixed two-shore restriction")
    missing = tuple(missing)
    if budgets is None:
        budgets = (1,) * len(missing).bit_length()
    opposite, signs, batches = run_inverter(missing, budgets, data.variables+1)
    matching = dual_rail_matching(side, missing, opposite)
    result = InstructionResult(missing, opposite, matching, signs, batches, None, (), None)
    if len(matching) == side:
        colors = list(range(side)) + [0]*(side+2)
        for a, b in matching:
            colors[side+b] = a
        plan = (ColorArm(0, tuple(colors), frozenset()),)
        result.proof = insert_transcript(proof_for_color_plan(data, plan), signs)
        return result
    # Alternating reachability gives a maximum independent set of the missing graph.
    mate = dict((b, a) for a, b in matching)
    reached = set(range(side)) - dict(matching).keys()
    visited = set()
    pending = sorted(reached)
    while pending:
        a = pending.pop()
        for b in range(side):
            if not missing[side*a+b] or b in visited:
                continue
            visited.add(b)
            other = mate[b]
            if other not in reached:
                reached.add(other)
                pending.append(other)
    clique = tuple(sorted([*reached, *(side+b for b in range(side) if b not in visited)]))
    result.clique = clique[:side+1]
    result.word = data.host.lift({v+1 for v in result.clique})
    result.word.extend(bytes(3*len(data.graph)))
    return result
