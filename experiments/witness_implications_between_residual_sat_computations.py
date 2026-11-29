"""Explicit residual SAT decisions and ordinary resolution of their verifier implication."""

from dataclasses import dataclass

from decision_trace_and_witness_correctness import InputProof, recover_source_clause
from interpolating_two_native_parity_computations import eliminate


def ordered(clause):
    return tuple(sorted(clause, key=lambda literal: (abs(literal), literal)))


def elimination_proof(source, order):
    proof = InputProof(source)
    current = [proof.premise(row) for row in source]
    for site in order:
        current = eliminate(proof, current, site)
    return proof, current


def enumeration_on_fixed_sites(source, n, fixed):
    """Compute SAT after fixing just these zero-based witness sites, numbering all gates."""
    fixed = frozenset(fixed)
    free = [i for i in range(n) if i not in fixed]
    gates = []

    def gate(parents, table):
        output = n+len(gates)
        gates.append((tuple(parents), table))
        return output

    def combine(nodes, table, identity):
        if not nodes:
            return gate((), identity)
        node = nodes[0]
        for other in nodes[1:]:
            node = gate((node, other), table)
        return node

    candidates = []
    for bits in range(1 << len(free)):
        completion = {site: bits >> j & 1 for j, site in enumerate(free)}
        flags = []
        for clause in source:
            parents = sorted({abs(l)-1 for l in clause if abs(l)-1 in fixed})
            table = 0
            for pattern in range(1 << len(parents)):
                word = dict(completion)
                word.update((site, pattern >> j & 1) for j, site in enumerate(parents))
                table |= int(any(word[abs(l)-1] == int(l > 0) for l in clause)) << pattern
            flags.append(gate(parents, table))
        candidates.append(combine(flags, 8, 1))
    return gates, combine(candidates, 14, 0)


@dataclass
class ClauseChecker:
    clauses: tuple
    flags: tuple
    joins: list
    output: int
    rows: list

    @classmethod
    def print(cls, clauses, last_used):
        clauses = tuple(map(ordered, clauses))
        flags = tuple(range(last_used+1, last_used+1+len(clauses)))
        rows = []
        for clause, flag in zip(clauses, flags):
            rows.extend((-literal, flag) for literal in clause)
            rows.append((*clause, -flag))
        if not flags:
            return cls(clauses, (), [], last_used+1, [(last_used+1,)])
        root = flags[0]
        last_used = flags[-1]
        joins = []
        for other in flags[1:]:
            last_used += 1
            joins.append((root, other, last_used))
            rows.extend(((-last_used, root), (-last_used, other), (-root, -other, last_used)))
            root = last_used
        output = last_used+1
        rows.extend(((-output, root), (-root, output)))
        return cls(clauses, flags, joins, output, rows)

    def values(self, raw):
        values = dict(raw)
        for clause, flag in zip(self.clauses, self.flags):
            values[flag] = int(any(values[abs(l)] == int(l > 0) for l in clause))
        for left, right, output in self.joins:
            values[output] = values[left] & values[right]
        values[self.output] = int(all(values[f] for f in self.flags))
        return values


def source_from_acceptance(proof, checker):
    """Derive each checked clause guarded by the negated verifier output."""
    root = checker.joins[-1][2] if checker.joins else checker.flags[0]
    guarded = {root: proof.premise((-checker.output, root))}
    for left, right, output in reversed(checker.joins):
        for parent in (left, right):
            guarded[parent] = proof.resolve(guarded[output], proof.premise((-output, parent)), output)
    return {frozenset(c): proof.resolve(guarded[flag], proof.premise((*c, -flag)), flag)
            for c, flag in zip(checker.clauses, checker.flags)}


def acceptance_from_clauses(proof, checker, guard, guarded):
    """Turn each guard-or-clause into guard-or-satisfaction, then conjoin."""
    if not checker.flags:
        node = proof.premise((checker.output,))
        return proof.add((guard, checker.output), "weakening", (node,))
    flags = {}
    for clause, flag in zip(checker.clauses, checker.flags):
        step = guarded[frozenset(clause)]
        for literal in clause:
            step = proof.resolve(step, proof.premise((-literal, flag)), literal)
        if not clause:
            step = proof.add((guard, flag), "weakening", (step,))
        flags[flag] = step
    for left, right, output in checker.joins:
        edge = proof.premise((-left, -right, output))
        step = proof.resolve(flags[left], edge, left)
        flags[output] = proof.resolve(flags[right], step, right)
    root = checker.joins[-1][2] if checker.joins else checker.flags[0]
    return proof.resolve(flags[root], proof.premise((-root, checker.output)), root)


class GuardedInputs:
    """Play an existing resolution derivation with the same guard on every input."""

    def __init__(self, proof, inputs):
        self.resolve = proof.resolve
        self.inputs = inputs

    def premise(self, row):
        return self.inputs[frozenset(row)]


def prove_verifier_to_residual(source, old_count, blocks, decorated, order):
    original = source if blocks is None else [row for block in blocks for row in block]
    verifier = ClauseChecker.print(original, old_count)
    elimination, final = elimination_proof(source, order)
    residual = ClauseChecker.print([elimination.steps[j].clause for j in final], verifier.output)
    proof = InputProof(verifier.rows+residual.rows)
    guarded = source_from_acceptance(proof, verifier)
    if blocks is not None:
        native = GuardedInputs(proof, guarded)
        guarded = {frozenset(c): recover_source_clause(native, block, decorated)
                   for c, block in zip(source, blocks)}
    projected = []
    for step in elimination.steps:
        if step.rule == "input":
            projected.append(guarded[step.clause])
        else:
            left, right = (projected[i] for i in step.parents)
            projected.append(proof.resolve(left, right, step.pivot))
    terminal = {elimination.steps[j].clause: projected[j] for j in final}
    conclusion = acceptance_from_clauses(proof, residual, -verifier.output, terminal)
    return proof, conclusion, verifier, residual
