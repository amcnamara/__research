"""Replay fixed numbered addresses with specified or inferred resolution variables."""

from dataclasses import dataclass

from check_literal_gate_extraction_on_the_numbered_half_clique_host import gate_axioms
from interpolating_two_native_parity_computations import Proof


@dataclass(frozen=True)
class AddressProof:
    # An original axiom has its integer address. A fixed extension axiom has its signed tuple.
    # A resolution has two earlier line numbers and a variable (zero asks for inference).
    instructions: tuple
    definitions: tuple
    truth: int
    width: int


def validate_schema(schema, host):
    """Check the DAG, axiom addresses and freshness before interpreting source signs."""
    physical = len(host.fields) + 3*len(host.permissions)
    row_count = len(host.clauses) + 8*len(host.permissions)
    if schema.truth <= physical or schema.width < 0 or not schema.instructions:
        raise ValueError("invalid fresh truth constant, width or empty program")
    fresh = {schema.truth}
    extension = {frozenset((schema.truth,))}
    for g, op, a, b in schema.definitions:
        if (g <= physical or g in fresh or op not in ("and", "or") or
                any(not (0 < abs(v) <= physical or abs(v) in fresh) for v in (a, b))):
            raise ValueError("gate is not a fresh definition on earlier names")
        fresh.add(g)
        extension.update(map(frozenset, gate_axioms(op, a, b, g)))
    for i, instruction in enumerate(schema.instructions):
        if instruction[0] == "A" and len(instruction) == 2:
            row = instruction[1]
            if isinstance(row, int):
                if not 0 <= row < row_count or schema.width < 3:
                    raise ValueError("invalid original address or axiom width")
            else:
                clause = frozenset(row)
                if (clause not in extension or len(clause) > schema.width or
                        any(-x in clause for x in clause)):
                    raise ValueError("invalid fixed extension axiom")
        elif instruction[0] == "R" and len(instruction) == 4:
            _, a, b, pivot = instruction
            if not (0 <= a < i and 0 <= b < i and pivot >= 0):
                raise ValueError("invalid parent index or pivot")
        else:
            raise ValueError("unrecognized address instruction")


def address_proof(data, certificate, unnamed=(), width=3):
    """Replace the complete output clauses by leaf addresses and fixed parent indices."""
    steps = certificate.proof.steps
    leaves = {step.clause for step in steps if step.rule == "A"}
    extension = {frozenset((certificate.truth,))}
    for v, op, a, b in certificate.definitions:
        if min(abs(a), abs(b)) < 1 or max(abs(a), abs(b)) >= v:
            raise ValueError("invalid fixed gate definition")
        extension.update(map(frozenset, gate_axioms(op, a, b, v)))
    addresses = {}
    needed = leaves - extension
    for i, row in enumerate(data.host.clauses):
        key = frozenset(row)
        if key in needed:
            addresses[key] = i
    for i, row in enumerate(data.host.printed_permissions(data.graph), len(data.host.clauses)):
        key = frozenset(row)
        if key in needed:
            addresses[key] = i
    if addresses.keys() != needed:
        raise ValueError("a physical proof leaf has no numbered address")
    instructions = []
    unnamed = set(unnamed)
    for i, step in enumerate(steps):
        if len(step.clause) > width:
            raise ValueError("line exceeds the supplied width")
        if step.rule == "A":
            leaf = addresses.get(step.clause, tuple(sorted(step.clause)))
            instructions.append(("A", leaf))
        elif step.rule == "resolution":
            instructions.append(("R", *step.parents, 0 if i in unnamed else abs(step.pivot)))
        else:
            raise ValueError("expected a pure resolution trace")
    if certificate.root != len(instructions)-1 or steps[-1].clause:
        raise ValueError("expected a refutation")
    return AddressProof(tuple(instructions), certificate.definitions, certificate.truth, width)


def replay(schema, host, graph):
    """Reconstruct a complete signed proof from its fixed addresses on this permission word."""
    validate_schema(schema, host)
    suffix = tuple(host.printed_permissions(graph))
    start = len(host.clauses)
    proof = Proof((), ())
    for i, instruction in enumerate(schema.instructions):
        if instruction[0] == "A":
            row = instruction[1]
            if isinstance(row, int):
                row = host.clauses[row] if row < start else suffix[row-start]
            proof.add(row, "A")
            continue
        _, a, b, variable = instruction
        first, second = proof.steps[a].clause, proof.steps[b].clause
        opposite = [x for x in first if -x in second]
        if len(opposite) != 1 or variable and abs(opposite[0]) != variable:
            return None, i
        line = proof.resolve(a, b, opposite[0])
        if line is None or len(proof.steps[line].clause) > schema.width:
            return None, i
    if proof.steps[-1].clause:
        return None, len(proof.steps)-1
    return proof, None


def resolution_cubes(schema, host):
    """Yield the exact disjoint permission subcubes and their unnamed pivot choices.

    A two-bit mask gives the possible on/off signs of a literal under its own source
    coordinate. The same private name can also occur with a fixed sign on other leaves.
    """
    validate_schema(schema, host)
    start = len(host.clauses)
    count = len(host.permissions)
    suffix = tuple(host.printed_permissions([0]*count))
    first_private = len(host.fields)+1
    coordinate = {first_private+3*j: j for j in range(count)}

    def cell(choices):
        allowed = {}
        rows = []
        for i, instruction in enumerate(schema.instructions):
            if instruction[0] == "A":
                row = instruction[1]
                switch = None
                if isinstance(row, int):
                    if row < start:
                        row = host.clauses[row]
                    else:
                        block, offset = divmod(row-start, 8)
                        if offset == 7:
                            switch = first_private+3*block
                        row = suffix[8*block+offset]
                rows.append({abs(x): (1 if abs(x) == switch else 3 if x > 0 else 0)
                             for x in row})
                continue
            _, a, b, pivot = instruction
            left, right = rows[a], rows[b]
            common = left.keys() & right.keys()
            if not pivot:
                if i not in choices:
                    return "split", i, tuple(sorted(common))
                pivot = choices[i]
            if pivot not in common:
                return None
            for v in common:
                valid = left[v] ^ right[v]
                if v != pivot:
                    valid ^= 3
                if valid != 3:
                    if not valid:
                        return None
                    bit = coordinate[v]
                    allowed[bit] = allowed.get(bit, 3) & valid
                    if not allowed[bit]:
                        return None
            result = right | left
            del result[pivot]
            if len(result) > schema.width:
                return None
            rows.append(result)
        return None if rows[-1] else ("cube", allowed, choices)

    stack = [{}]
    while stack:
        choices = stack.pop()
        answer = cell(choices)
        if answer is None:
            continue
        kind, x, y = answer
        if kind == "cube":
            yield x, y
        else:
            stack.extend(choices | {x: v} for v in reversed(y))
