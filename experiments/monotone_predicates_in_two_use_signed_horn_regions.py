"""Compile monotone forbidden-set predicates to signed ternary Horn gates with two-use wires."""

from collections import defaultdict
from itertools import combinations

from fork_trees_for_signed_horn_matching_regions import AND, EXACT_ONE, FORK, Circuit


FALSE = 0
TRUE = -1


class Monotone:
    def __init__(self, inputs):
        self.inputs = inputs
        self.gates = {}
        self.named = {}

    def gate(self, kind, a, b):
        if a == b:
            return a
        neutral, absorbing = (TRUE, FALSE) if kind == "and" else (FALSE, TRUE)
        if absorbing in (a, b):
            return absorbing
        if a == neutral:
            return b
        if b == neutral:
            return a
        key = (kind, min(a, b), max(a, b))
        if key not in self.named:
            v = self.inputs+len(self.gates)+1
            self.named[key] = v
            self.gates[v] = key
        return self.named[key]

    def fold(self, kind, bits):
        group = list(bits)
        if not group:
            return TRUE if kind == "and" else FALSE
        while len(group) > 1:
            joined = [self.gate(kind, a, b) for a, b in zip(group[::2], group[1::2])]
            group = joined + (group[-1:] if len(group) % 2 else [])
        return group[0]

    def at_least(self, inputs, k):
        reach = [TRUE]+[FALSE]*k
        for v in inputs:
            for j in range(k, 0, -1):
                reach[j] = self.gate("or", reach[j], self.gate("and", reach[j-1], v))
        return reach[k]


def reject_signal(circuit, signal):
    a, b, mismatch, free_a, free_b = (circuit.fresh() for _ in range(5))
    circuit.put((signal, a, b), FORK)
    circuit.put((a, mismatch, free_a), FORK)
    circuit.put((b, -mismatch, free_b), FORK)


def print_predicate(logic, forbidden, colors):
    """The exact feasible boundary is the zero set of the forbidden circuit."""
    circuit = Circuit()
    inputs = [circuit.fresh() for _ in range(logic.inputs)]
    used = set()
    for group in colors:
        options = list(group)
        if not 1 <= len(options) <= 3 or len(set(options)) != len(options) or used.intersection(options):
            raise ValueError("nomination clauses need disjoint, nonempty groups of up to three inputs")
        used.update(options)
        options.extend(circuit.fresh() for _ in range(3-len(options)))
        circuit.put(options, EXACT_ONE)
    if used != set(inputs):
        raise ValueError("every circuit input must be nominated exactly once")
    if forbidden == FALSE:
        return circuit.tables, inputs
    if forbidden == TRUE:
        site = circuit.fresh()
        reject_signal(circuit, site)
        reject_signal(circuit, -site)
        return circuit.tables, inputs
    live = set()
    todo = [forbidden]
    uses = defaultdict(list)
    while todo:
        v = todo.pop()
        if v in live:
            continue
        live.add(v)
        if v in logic.gates:
            _, a, b = logic.gates[v]
            uses[a].append((v, 0))
            uses[b].append((v, 1))
            todo.extend((a, b))
    root = {v: inputs[v-1] if v <= logic.inputs else circuit.fresh() for v in sorted(live)}
    port = {}
    for v, sinks in sorted(uses.items()):
        if len(sinks) == 1:
            port[sinks[0]] = root[v]
        else:
            leaves = [circuit.fresh() for _ in sinks]
            circuit.tree(root[v], leaves)
            port.update(zip(sinks, leaves))
    for v in sorted(logic.gates.keys() & live):
        kind, _, _ = logic.gates[v]
        names = (root[v], port[v, 0], port[v, 1])
        if kind == "and":
            circuit.put(names, AND)
        else:
            circuit.put(tuple(-x for x in names), FORK)
    reject_signal(circuit, root[forbidden])
    return circuit.tables, inputs


def cycle_predicate(edges):
    """Incremental monotone connectivity. An edge closes a cycle at its first redundant insertion."""
    logic = Monotone(len(edges))
    vertices = sorted({v for edge in edges for v in edge})
    reach = {(a, b): (TRUE if a == b else FALSE) for a in vertices for b in vertices}
    failed = []
    for j, (u, v) in enumerate(edges, 1):
        failed.append(logic.gate("and", j, reach[u, v]))
        previous = reach.copy()
        for a, b in combinations(vertices, 2):
            forward = logic.gate("and", previous[a, u], previous[v, b])
            reverse = logic.gate("and", previous[a, v], previous[u, b])
            new = logic.gate("and", j, logic.gate("or", forward, reverse))
            reach[a, b] = reach[b, a] = logic.gate("or", previous[a, b], new)
    return logic, logic.fold("or", failed)


def uniform_or_broken(formula, variables):
    """Uniform rank n+1, with two adjacent missing bases per satisfying assignment."""
    n = variables
    logic = Monotone(2*n+2)
    pairs = [(2*j+1, 2*j+2) for j in range(n)]  # Zero and one choices.
    a, b = 2*n+1, 2*n+2
    clauses = [logic.gate("or", zero, one) for zero, one in pairs]
    for row in formula:
        clauses.append(logic.fold("or", (pairs[abs(v)-1][int(v > 0)] for v in row)))
    clauses.append(logic.gate("or", a, b))
    wrong = logic.fold("and", clauses)
    over = logic.at_least(range(1, logic.inputs+1), n+2)
    return logic, logic.gate("or", wrong, over)
