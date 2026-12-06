"""Produce literal width-three refutations with definitions selected only by Hall rows."""

from collections import deque
from copy import copy
from itertools import combinations

from interpolating_two_native_parity_computations import Proof
from matched_components_at_the_clause_cutoff import maximum_matching


def deficient_rows(matrix):
    """Read one deficient row set, or return a perfect matching on a positive graph."""
    n = len(matrix)
    if not n or any(len(row) != n or any(bit not in (0, 1) for bit in row) for row in matrix):
        raise ValueError("expected a nonempty square permission matrix")
    neighbors = [tuple(j for j, value in enumerate(row) if value) for row in matrix]
    matched, owner = maximum_matching(range(n), neighbors)
    if len(matched) == n:
        return (), tuple(matched[i] for i in range(n))
    reached = set(range(n)) - matched.keys()
    queue = deque(sorted(reached))
    columns = set()
    while queue:
        row = queue.popleft()
        for j in neighbors[row]:
            if j in columns:
                continue
            columns.add(j)
            other = owner[j]
            if other not in reached:
                reached.add(other)
                queue.append(other)
    assert len(columns) < len(reached)
    return tuple(sorted(reached)), ()


class NarrowProof:
    """A width-three resolution DAG and its acyclic, singly defined gate variables."""

    def __init__(self, inputs):
        self.last = inputs
        self.proof = Proof((), ())
        self.facts = {}
        self.axioms = set()
        self.definitions = {}
        self.cache = {}
        self.local_claims = 0
        self.max_local_variables = 0
        self.truth = self.axiom((1,))

    def clause(self, line):
        return self.proof.steps[line].clause

    def record(self, literals, rule, parents=(), pivot=0):
        row = frozenset(literals)
        assert len(row) <= 3 and not any(-lit in row for lit in row)
        if row not in self.facts:
            self.facts[row] = self.proof.add(row, rule, parents, pivot)
        return self.facts[row]

    def axiom(self, literals):
        row = frozenset(literals)
        self.axioms.add(row)
        return self.record(row, "A")

    def resolve(self, first, second, lit):
        a, b = self.clause(first), self.clause(second)
        assert lit in a and -lit in b
        return self.record((a - {lit}) | (b - {-lit}), "resolution", (first, second), lit)

    def weaken(self, line, new):
        assert self.clause(line) <= set(new)
        return self.record(new, "weakening", (line,))

    def gate(self, op, a, b, *, fresh=False):
        if not fresh:
            identity = 1 if op == "and" else -1
            if a == -identity or b == -identity or a == -b:
                return -identity
            if a == b or b == identity:
                return a
            if a == identity:
                return b
        a, b = sorted((a, b))
        key = (op, a, b)
        if not fresh and key in self.cache:
            return self.cache[key]
        self.last += 1
        g = self.last
        if op == "and":
            clauses = ((-g, a), (-g, b), (g, -a, -b))
        else:
            assert op == "or"
            clauses = ((g, -a), (g, -b), (-g, a, b))
        indices = tuple(self.axiom(row) for row in clauses)
        self.definitions[g] = (op, a, b, indices)
        if not fresh:
            self.cache[key] = g
        return g

    def scope(self, op, a, b, context):
        """Include just the defining clauses of this operation in a local deduction."""
        answer = self.gate(op, a, b)
        key = (op, *sorted((a, b)))
        if self.cache.get(key) == answer:
            context.update(self.definitions[answer][3])
        return answer

    def guarded(self, conditions):
        """Build the single literal representing a conjunction and derive its implications."""
        chain = []
        implications = {}
        guard = None
        for literal in conditions:
            a = guard if guard is not None else literal
            child = self.gate("and", a, literal, fresh=True)
            relation = self.facts[frozenset((-child, a))]
            implications = {k: self.resolve(relation, v, a) for k, v in implications.items()}
            implications[literal] = self.facts[frozenset((-child, literal))]
            chain.append((child, a, literal))
            guard = child
        return guard, implications, chain

    def propagate(self, context, assumptions, guard=None):
        """Keep a resolution reason for each forced bit, optionally under a single guard."""
        forced = dict(assumptions)
        context = tuple(sorted(context))
        while True:
            before = len(forced)
            for line in context:
                row = self.clause(line)
                if any(lit in forced for lit in row):
                    continue
                available = [lit for lit in row if -lit not in forced]
                if len(available) > 1:
                    continue
                reason = line
                for lit in sorted(row):
                    if -lit in forced:
                        reason = self.resolve(reason, forced[-lit], lit)
                target = list(available)
                if guard is not None:
                    target.append(-guard)
                    reason = self.weaken(reason, target)
                if not available:
                    return reason
                forced[available[0]] = reason
            if len(forced) == before:
                return None

    def local(self, literals, context):
        """Compile a constant-scope implication into ordinary width-three proof lines."""
        target = frozenset(literals) - {-1}
        if 1 in target or any(-lit in target for lit in target):
            return None
        if target in self.facts:
            return self.facts[target]
        assert 0 < len(target) <= 3
        assumptions = sorted((-lit for lit in target), key=abs)
        guard, implications, chain = self.guarded(assumptions)
        active = {self.truth, *(item for item in context if item is not None)}
        self.local_claims += 1
        variables = {abs(lit) for line in active for lit in self.clause(line)}
        self.max_local_variables = max(self.max_local_variables, len(variables))
        root = self.propagate(active, implications, guard)
        if root is None:
            raise AssertionError("unit resolution did not prove the local implication")
        for child, a, b in reversed(chain):
            rule = self.facts[frozenset((child, -a, -b))]
            root = self.resolve(rule, root, child)
        assert self.clause(root) == target
        return root

    def fork(self):
        other = copy(self)
        other.proof = Proof((), ())
        other.proof.steps = self.proof.steps.copy()
        other.facts = self.facts.copy()
        other.axioms = self.axioms.copy()
        return other


def restricted_trace(proof, root, pins):
    """Restrict the DAG to its permission face, eliminating weakening by subclauses."""
    true = set(pins)
    if any(-lit in true for lit in true):
        raise ValueError("contradictory permission pins")
    false = {-lit for lit in true}
    result = Proof((), ())
    derived = {}
    for index in proof.trace(root):
        step = proof.steps[index]
        if true & step.clause:
            continue
        remaining = step.clause - false
        if step.rule == "A":
            line = result.add(remaining, "A")
        elif step.rule == "weakening":
            line = derived[step.parents[0]]
        else:
            a, b = step.parents
            pivot = step.pivot
            if pivot in true:
                line = derived[b]
            elif -pivot in true:
                line = derived[a]
            else:
                first, second = derived[a], derived[b]
                if pivot not in result.steps[first].clause:
                    line = first
                elif -pivot not in result.steps[second].clause:
                    line = second
                else:
                    line = result.resolve(first, second, pivot)
                    assert line is not None
        assert result.steps[line].clause <= remaining
        derived[index] = line
    assert not result.steps[derived[root]].clause
    return result, derived[root]


def shared_row_counts(solver, sites, prefixes, final_context):
    """Count occupied rows by column prefix from pairwise exclusions on each column.

    Cells may be signed wires or the constants ±1. The caller supplies the
    row-prefix OR wires and the short binary column-exclusion proofs in solver.
    Return every threshold on the last column for each prefix of rows.
    """
    r, n = len(sites), len(sites[0])
    thresholds = {}
    column_or = {}
    lemmas = {}

    def count(i, j, t):
        if t <= 0:
            return 1
        if t > i or j == 0:
            return -1
        return thresholds[i, j, t]

    def recurrence(i, j, t, context):
        if t <= 0 or t > i or j == 0:
            return count(i, j, t)
        row = i-1
        extra = solver.scope("and", prefixes[row][j], count(i-1, j, t-1), context)
        return solver.scope("or", count(i-1, j, t), extra, context)

    for i, row in enumerate(range(r), 1):
        for j in range(1, n+1):
            site = sites[row][j-1]
            prefix, previous = prefixes[row][j], prefixes[row][j-1]
            old_column = column_or.get((i-1, j), -1)
            common = {solver.truth}
            solver.scope("or", previous, site, common)
            column = solver.scope("or", old_column, site, common)
            column_or[i, j] = column
            # Pairwise column exclusions imply that this site excludes their entire prefix.
            exclude = None
            for h, other in enumerate(range(i-1), 1):
                earlier = sites[other][j-1]
                old = column_or.get((h-1, j), -1)
                pair = frozenset((-site, -earlier)) - {-1}
                exclusion = None if 1 in pair or any(-lit in pair for lit in pair) else solver.facts[pair]
                context = {exclusion, exclude}
                joined = solver.scope("or", old, earlier, context)
                exclude = solver.local((-site, -joined), context)
            common.add(exclude)
            for t in range(1, r+1):
                scopes = set(common)
                live = recurrence(i, j, t, scopes)
                thresholds[i, j, t] = live
                previous_count = recurrence(i, j-1, t, scopes)
                previous_lower = recurrence(i, j-1, t-1, scopes)
                final_context.update(line for line in scopes if line is not None)
                for old_t in (t-1, t):
                    scopes.update(lemmas.get((i-1, j, old_t), ()))
                equal = solver.local((-live, previous_count, column), scopes)
                shift = solver.local((-live, previous_lower), scopes)
                lemmas[i, j, t] = (equal, shift)
                final_context.update(line for line in (equal, shift) if line is not None)
    return {(i, t): count(i, n, t) for i in range(r+1) for t in range(r+2)}


class RowSetLayout:
    """The fixed matching witness CNF plus a definitional circuit indexed by one row set."""

    def __init__(self, n, selected):
        if n < 1 or not selected or tuple(sorted(set(selected))) != tuple(selected):
            raise ValueError("expected sorted distinct Hall rows")
        if min(selected) < 0 or max(selected) >= n:
            raise ValueError("Hall row lies outside the input")
        self.n, self.selected = n, tuple(selected)
        self.prover = solver = NarrowProof(1 + 2*n*n)
        self.permissions = [[2 + i*n + j for j in range(n)] for i in range(n)]
        self.sites = [[v + n*n for v in row] for row in self.permissions]
        self.prefixes = []
        for row, bits in zip(self.sites, self.permissions):
            prefix = [-1]
            for site, bit in zip(row, bits):
                solver.axiom((-site, bit))
                prefix.append(solver.gate("or", prefix[-1], site))
            solver.axiom((prefix[-1],))
            self.prefixes.append(prefix)
        for j in range(n):
            for a, b in combinations(range(n), 2):
                solver.axiom((-self.sites[a][j], -self.sites[b][j]))
        self.base_last = solver.last
        self.base_axioms = len(solver.axioms)
        self.root = self.make_counts()

    def make_counts(self):
        self.final_context = set(self.prover.facts.values())
        totals = shared_row_counts(self.prover, [self.sites[i] for i in self.selected],
                                  [self.prefixes[i] for i in self.selected], self.final_context)
        return totals[len(self.selected), len(self.selected)]

    def refute(self, matrix):
        """Return an independently checkable ordinary proof using only the actual zero pins."""
        n = self.n
        if len(matrix) != n or any(len(row) != n for row in matrix):
            raise ValueError("wrong matrix size")
        neighbors = {j for i in self.selected for j, bit in enumerate(matrix[i]) if bit}
        if len(neighbors) >= len(self.selected):
            raise ValueError("this layout's selected rows have no Hall deficiency on the input")
        solver = self.prover.fork()
        pins = {solver.axiom((-bit,)) for row, bits in zip(matrix, self.permissions)
                for value, bit in zip(row, bits) if not value}
        conflict = solver.propagate(self.final_context | pins, {})
        assert conflict is not None and not solver.clause(conflict)
        return solver, conflict


def matching_or_refutation(matrix):
    """Return a matching or the row layout together with a pure proof on the input face."""
    rows, matching = deficient_rows(matrix)
    if matching:
        return matching, None
    layout = RowSetLayout(len(matrix), rows)
    solver, root = layout.refute(matrix)
    pins = {-bit for row, bits in zip(matrix, layout.permissions)
            for value, bit in zip(row, bits) if not value}
    proof, end = restricted_trace(solver.proof, root, pins)
    return None, (layout, proof, end)
