"""Match unpaired clauses to independent flips of the paired NAE components."""

from collections import deque
from dataclasses import dataclass
from fractions import Fraction

from mixed_nae_rounding_at_the_original_clause_cutoff import (
    GaussianQuantiles, conditional_mixed_word, constraints, feasible_vectors,
    tri_bad_interval,
)
from signed_population_classes_on_robust_row_inputs import loss


@dataclass
class ComponentPlan:
    triangles: tuple
    unpaired: tuple
    reference: int
    representatives: dict
    kept_core: tuple
    kept: tuple
    penalty: int
    chosen_literals: tuple

    def lift(self, raw_word):
        """Orient each designated component to satisfy its assigned clause."""
        flips = {
            self.representatives[abs(lit)]
            for lit in self.chosen_literals
            if raw_word[abs(lit)] == int(lit < 0)
        }
        return {v: raw_word[v] ^ int(component in flips)
                for v, component in self.representatives.items() if v != self.reference}


def connected_sets(neighbors):
    missing = set(neighbors)
    while missing:
        start = missing.pop()
        component = {start}
        queue = deque([start])
        while queue:
            current = queue.popleft()
            for other in neighbors[current]:
                if other in missing:
                    missing.remove(other)
                    component.add(other)
                    queue.append(other)
        yield component


def maximum_matching(rows, incidence):
    matched, owner = {}, {}
    for root in rows:
        parent = {}
        queue = deque([root])
        free = None
        while queue and free is None:
            u = queue.popleft()
            for v in incidence[u]:
                if v in parent:
                    continue
                parent[v] = u
                if v not in owner:
                    free = v
                    break
                queue.append(owner[v])
        while free is not None:
            u = parent[free]
            old = matched.get(u)
            matched[u] = free
            owner[free] = u
            free = old
    return matched, owner


def plan(clauses):
    clauses = tuple(tuple(row) for row in clauses)
    if not clauses or any(len(row) != 3 or any(type(v) is not int or v == 0 for v in row)
                          or len({abs(v) for v in row}) != 3 for row in clauses):
        raise ValueError("expected nonempty proper signed ternary clauses")
    tests, reference = constraints(clauses)
    triangles = tuple(row for row in tests if len(row) == 3)
    unpaired = tuple(row[:3] for row in tests if len(row) == 4)
    names = sorted({abs(v) for row in clauses for v in row} | {reference})
    gauge = {v: set() for v in names}
    for triangle in triangles:
        a, b, c = map(abs, triangle)
        gauge[a].add(b)
        gauge[b].update((a, c))
        gauge[c].add(b)
    representatives = {}
    for sites in connected_sets(gauge):
        representatives.update(dict.fromkeys(sites, min(sites)))
    anchor = representatives[reference]

    # Negative vertices are rows, positive ones are components of old bits.
    incidence = {-i-1: {} for i in range(len(unpaired))}
    for i, row in enumerate(unpaired):
        for lit in row:
            v = representatives[abs(lit)]
            if v != anchor:
                incidence[-i-1][v] = lit
                incidence.setdefault(v, {})[-i-1] = lit
    kept_core, kept, penalty, choices = [], [], 0, []
    for vertices in connected_sets(incidence):
        rows = sorted(u for u in vertices if u < 0)
        matched, owner = maximum_matching(rows, incidence)
        core = set(rows) - matched.keys()
        deficiency = len(core)
        queue = deque(sorted(core))
        seen = set()
        while queue:
            u = queue.popleft()
            for v in incidence[u]:
                if v in seen:
                    continue
                seen.add(v)
                mate = owner[v]  # A free neighbor would complete an augmenting path.
                if mate not in core:
                    core.add(mate)
                    queue.append(mate)
        kept_core.extend(-u-1 for u in core)
        if 8*deficiency < len(core):
            penalty += deficiency
            protect = set()
        else:
            protect = core
            kept.extend(-u-1 for u in core)
        choices.extend(incidence[u][v] for u, v in matched.items() if u not in protect)
    return ComponentPlan(triangles, unpaired, reference, representatives,
                         tuple(sorted(kept_core)), tuple(sorted(kept)), penalty, tuple(choices))


def margin_bound(policy):
    """Return a certified normalized slack, or None outside the strict bound."""
    r = len(policy.triangles)
    m = 2*r + len(policy.unpaired)
    fixed = policy.penalty + Fraction(len(policy.kept), 8)
    goal = Fraction(3*m, 32) - fixed
    if not r:
        return goal/m if goal > 0 else None
    terms = 2
    while True:
        low, high = tri_bad_interval(terms)
        if r*low > goal:
            return None
        lower, upper = (goal-r*high)/m, (goal-r*low)/m
        if lower > 0 and upper < 2*lower:
            return lower
        terms *= 2


def solve(clauses):
    """Deterministic strict passer on YES whenever the certified budget holds."""
    clauses = tuple(tuple(row) for row in clauses)
    policy = plan(clauses)
    margin = margin_bound(policy)
    if margin is None:
        return None
    reference = policy.reference
    names = tuple(v for v in policy.representatives if v != reference)

    def verify(bits):
        word = policy.lift({v: bits.get(v, 0) ^ bits.get(reference, 0) for v in names})
        return word if 32*loss(clauses, word) < 3*len(clauses) else None

    quick = verify({})
    if quick is not None:
        return quick
    tests = policy.triangles + tuple((*policy.unpaired[i], reference) for i in policy.kept)
    if not tests:
        return None
    vectors, _ = feasible_vectors(tests, margin)
    if vectors is None:
        return None
    n = len(vectors)
    for j in range(n):
        quick = verify({v: int(row[j] < 0) for v, row in vectors.items()})
        if quick is not None:
            return quick
    grid = GaussianQuantiles(256*n/margin)
    return verify(conditional_mixed_word(vectors, tests, (grid.quantile(i) for i in range(grid.mesh))))
