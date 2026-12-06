"""Build a checkable coloring or one-vertex-split refutation from numbered half-clique clauses."""

from collections import deque
from dataclasses import dataclass
from itertools import combinations

from definitional_width_three_proofs_for_hall_row_sets import restricted_trace, shared_row_counts
from interpolating_two_native_parity_computations import Proof
from matched_components_at_the_clause_cutoff import maximum_matching
from width_three_consequences_of_numbered_clique_panels import LiteralGateProof, NumberedCliqueInput


@dataclass(frozen=True)
class ColorArm:
    # Signed one-based vertex to assume, or zero on an unconditional arm.
    guard: int
    colors: tuple
    suppressed: frozenset


def components(adjacency, vertices):
    left = set(vertices)
    while left:
        start = min(left)
        found = {start}
        pending = deque([start])
        left.remove(start)
        while pending:
            a = pending.popleft()
            fresh = adjacency[a] & left
            left -= fresh
            found |= fresh
            pending.extend(sorted(fresh))
        yield sorted(found)


def bipartition(adjacency, group):
    current = set(group)
    colors = {}
    for first in sorted(current):
        if first in colors:
            continue
        colors[first] = 0
        pending = deque([first])
        while pending:
            a = pending.popleft()
            for b in adjacency[a] & current:
                if b not in colors:
                    colors[b] = 1 - colors[a]
                    pending.append(b)
                elif colors[a] == colors[b]:
                    return None
    return colors


def complementary_pairs(complement, group):
    """A minimum coloring and a maximum original clique when the complement is bipartite."""
    sides = bipartition(complement, group)
    if sides is None:
        return None
    left = sorted(v for v in group if sides[v] == 0)
    right = set(group) - set(left)
    neighbors = {v: sorted(complement[v] & right) for v in left}
    matching, owner = maximum_matching(left, neighbors)
    pairs = [(a, b) for a, b in sorted(matching.items())]
    used = set(matching) | set(owner)
    classes = sorted([*pairs, *((v,) for v in sorted(set(group)-used))], key=min)
    colors = {v: c for c, part in enumerate(classes) for v in part}
    reached = set(left) - set(matching)
    visited = set()
    pending = deque(sorted(reached))
    while pending:
        a = pending.popleft()
        for b in neighbors[a]:
            if b in visited:
                continue
            visited.add(b)
            other = owner[b]
            if other not in reached:
                reached.add(other)
                pending.append(other)
    clique = tuple(sorted(reached | (right - visited)))
    assert len(clique) == len(classes)
    return colors, clique


def color_set(adjacency, vertices, limit):
    """Reuse colors on connected components and add palettes on complete joins."""
    def paint(group):
        if len(group) <= 1:
            return {v: 0 for v in group}
        parts = list(components(adjacency, group))
        if len(parts) > 1:
            return {v: c for part in parts for v, c in paint(part).items()}
        current = set(group)
        complement = {a: current - adjacency[a] - {a} for a in group}
        parts = list(components(complement, group))
        if len(parts) > 1:
            colors = {}
            offset = 0
            for part in parts:
                inside = paint(part)
                colors.update((v, c+offset) for v, c in inside.items())
                offset += max(inside.values())+1
            return colors
        bipartite = bipartition(adjacency, group)
        if bipartite is not None:
            return bipartite
        exact = complementary_pairs(complement, group)
        if exact is not None:
            return exact[0]
        colors = {}
        for v in sorted(group):
            used = {colors[w] for w in adjacency[v] if w in colors}
            colors[v] = next(i for i in range(len(group)) if i not in used)
        return colors

    colors = paint(vertices)
    return colors if max(colors.values(), default=-1) < limit else None


def adjacency_lists(graph, n):
    adjacency = [set() for _ in range(n)]
    for (a, b), on in zip(combinations(range(n), 2), graph, strict=True):
        if on:
            adjacency[a].add(b)
            adjacency[b].add(a)
    return adjacency


def visible_plan(graph, n):
    adjacency = adjacency_lists(graph, n)
    vertices = set(range(n))
    limit = n//2 - 1
    colors = color_set(adjacency, vertices, limit)
    if colors is not None:
        return (ColorArm(0, tuple(colors[v] for v in range(n)), frozenset()),)
    for v in range(n):
        outside = color_set(adjacency, vertices - {v}, limit)
        if outside is None:
            continue
        inside = color_set(adjacency, adjacency[v], limit - 1)
        if inside is None:
            continue
        outside[v] = 0
        inside[v] = max(inside.values(), default=-1) + 1
        suppressed = vertices - adjacency[v] - {v}
        return (ColorArm(-v-1, tuple(outside[x] for x in range(n)), frozenset((v,))),
                ColorArm(v+1, tuple(inside.get(x, 0) for x in range(n)), frozenset(suppressed)))
    return ()


def numbered_two_clique_word(printed):
    """Return a complete native word from a co-bipartite component meeting the target."""
    data = NumberedCliqueInput(printed)
    adjacency = adjacency_lists(data.graph, data.n)
    for group in components(adjacency, range(data.n)):
        if len(group) < data.n//2:
            continue
        vertices = set(group)
        complement = {a: vertices - adjacency[a] - {a} for a in group}
        result = complementary_pairs(complement, group)
        if result is None or len(result[1]) < data.n//2:
            continue
        chosen = result[1][:data.n//2]
        lifted = data.host.lift({v+1 for v in chosen})
        lifted.extend(bytes(3*len(data.graph)))
        return chosen, lifted
    return None


def charge_arm(native, arm, *, guarded_exclusions=None):
    solver = native.solver
    n, h = native.input.n, native.input.n//2
    q = max(arm.colors)+1
    assert 1 <= q < h
    guard = 1 if not arm.guard else (1 if arm.guard > 0 else -1) * native.vertex[abs(arm.guard)]
    gates = {}

    def under_guard(wire):
        if wire not in gates:
            context = set()
            gates[wire] = (solver.scope("and", guard, wire, context), context)
        return gates[wire]

    active = [under_guard(wire)[0] for wire in native.vertex[1:]]
    zero = {}
    for i in arm.suppressed:
        reasons = set(under_guard(native.vertex[i+1])[1])
        if arm.guard > 0:
            reasons.add(native.forbidden[tuple(sorted((arm.guard-1, i)))])
        zero[i] = solver.local((-active[i],), reasons)
    for a, b in combinations(range(n), 2):
        if arm.colors[a] != arm.colors[b]:
            continue
        reasons = under_guard(native.vertex[a+1])[1] | under_guard(native.vertex[b+1])[1]
        if guarded_exclusions is not None and (a, b) in guarded_exclusions:
            reasons.add(guarded_exclusions[a, b])
        elif (a, b) in native.forbidden:
            reasons.add(native.forbidden[a, b])
        else:
            assert a in zero or b in zero
            reasons.update((zero.get(a), zero.get(b)))
        solver.local((-active[a], -active[b]), reasons)

    sites = [[active[i] if color == j else -1 for j in range(q)] for i, color in enumerate(arm.colors)]
    prefixes = [[-1, *(active[i] if color <= j else -1 for j in range(q))]
                for i, color in enumerate(arm.colors)]
    count_context = set()
    totals = shared_row_counts(solver, sites, prefixes, count_context)
    cap = solver.local((-totals[n, h],), count_context)

    def count(i, t):
        return 1 if t <= 0 else totals[i, t]

    def update(i, t, ctx):
        extra = solver.scope("and", active[i-1], count(i-1, t-1), ctx)
        assert solver.scope("or", count(i-1, t), extra, ctx) == count(i, t)

    monotone = {}
    for i in range(1, n+1):
        for t in range(1, i+2):
            reasons = {monotone.get((i-1, t))}
            update(i, t, reasons)
            update(i, t-1, reasons)
            monotone[i, t] = solver.local((-count(i, t), count(i, t-1)), reasons)

    # Compare the real insertion-sort outputs to the unary thresholds of the same gated inputs.
    comparators = iter(native.comparators)
    old = [native.vertex[1]]
    bounds = [None]
    for i in range(2, n+1):
        moved = native.vertex[i]
        incoming = None
        new = [None] * i
        new_bounds = [None] * i
        for j in range(i-1, 0, -1):
            a, b, low, high, conjunction, disjunction = next(comparators)
            assert (a, b) == (old[j-1], moved)
            ga, defs_a = under_guard(a)
            gb, defs_b = under_guard(b)
            gl, defs_l = under_guard(low)
            gh, defs_h = under_guard(high)
            low_reasons = defs_a | defs_b | defs_l | conjunction
            lower_a = solver.local((-gl, ga), low_reasons)
            lower_b = solver.local((-gl, gb), low_reasons)
            upper = solver.local((-gh, ga, gb), defs_h | defs_a | defs_b | disjunction)
            reasons = {bounds[j-1], incoming, lower_a, lower_b}
            update(i, j+1, reasons)
            new_bounds[j] = solver.local((-gl, count(i, j+1)), reasons)
            new[j] = low
            incoming = solver.local((-gh, active[i-1], count(i-1, j)),
                                    {upper, bounds[j-1], incoming, monotone.get((i-1, j+1))})
            moved = high
        new[0] = moved
        reasons = {incoming}
        update(i, 1, reasons)
        new_bounds[0] = solver.local((-under_guard(moved)[0], count(i, 1)), reasons)
        old, bounds = new, new_bounds
    assert old[h-1] == native.success
    reasons = {cap, bounds[h-1], solver.facts[frozenset((native.success,))]}
    reasons |= under_guard(native.success)[1]
    if arm.guard:
        return solver.local((-guard,), reasons)
    root = solver.propagate({i for i in reasons if i is not None}, {})
    assert root is not None and not solver.clause(root)
    return root


@dataclass
class NativeCertificate:
    plan: tuple
    variables: int
    truth: int
    definitions: tuple
    proof: Proof
    root: int


def numbered_coloring_refutation(printed):
    """Return an original-numbered width-three proof, or None if no offered coloring works."""
    data = NumberedCliqueInput(printed)
    plan = visible_plan(data.graph, data.n)
    if not plan:
        return None
    return proof_for_color_plan(data, plan)


def proof_for_color_plan(data, plan):
    """Compile an acquired colour plan into the original-numbered proof DAG."""
    native = LiteralGateProof(data)
    conclusions = [charge_arm(native, arm) for arm in plan]
    solver = native.solver
    root = conclusions[0]
    if len(conclusions) == 2:
        hypothesis = native.vertex[abs(plan[0].guard)]
        root = solver.resolve(conclusions[0], conclusions[1], hypothesis)
    return export_native_proof(native, plan, root)


def export_native_proof(native, plan, root):
    """Remove weakenings and restore the numbered physical names of a checked root."""
    data, solver = native.input, native.solver
    pure, last = restricted_trace(solver.proof, root, ())

    def name(lit):
        v = abs(lit)
        if v == 1:
            v = data.variables+1
        elif v <= data.variables+1:
            v -= 1
        return v if lit > 0 else -v

    result = Proof((), ())
    numbered = {}
    for i in pure.trace(last):
        step = pure.steps[i]
        numbered[i] = result.add((name(lit) for lit in step.clause), step.rule,
                                 tuple(numbered[j] for j in step.parents),
                                 name(step.pivot) if step.pivot else 0)
    definitions = tuple((name(v), op, name(a), name(b))
                        for v, (op, a, b, _) in solver.definitions.items())
    return NativeCertificate(plan, data.variables, data.variables+1, definitions, result, numbered[last])
