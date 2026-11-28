"""Solve binary projections, draw from whole-table forests, and lift actual old witnesses."""

from collections import defaultdict, deque
from itertools import combinations, product

from forest_after_bounded_elimination import essential_axes, project_small_components, restrict_axes
from sampling_a_random_clause_forest import BITS, ForestLaw, greedy_forest, implication_components


def merge_zero_tests(tests):
    allowed = {}
    for scope, table in tests:
        zeros = {bits for bits, cost in table.items() if not cost}
        allowed[scope] = allowed.get(scope, zeros) & zeros
    # Merging can make another coordinate inessential. Every such move goes to a smaller scope.
    for size in (3, 2, 1):
        for scope in sorted(s for s in allowed if len(s) == size):
            bad = {bits: bits not in allowed[scope] for bits in product(BITS, repeat=size)}
            keep = essential_axes(scope, bad)
            if keep != scope:
                del allowed[scope]
                zeros = {bits for bits, fails in restrict_axes(scope, bad, keep).items() if not fails}
                allowed[keep] = allowed.get(keep, zeros) & zeros
    return allowed


def minimal_clauses(scope, allowed):
    """Return the inclusion-minimal partial assignments with no zero-cost extension, as clauses."""
    forbidden = []
    for size in range(len(scope)+1):
        for inds in combinations(range(len(scope)), size):
            seen = {tuple(bits[i] for i in inds) for bits in allowed}
            for values in product(BITS, repeat=size):
                if values in seen:
                    continue
                row = frozenset(-scope[i] if v else scope[i] for i, v in zip(inds, values))
                if not any(old <= row for old in forbidden):
                    forbidden.append(row)
    return [tuple(sorted(row, key=abs)) for row in forbidden]


def binary_word(sites, clauses):
    if any(not row for row in clauses):
        return None
    components = implication_components(sites, clauses)
    if any(components[v] == components[-v] for v in range(1, sites+1)):
        return None
    return [int(components[v] > components[-v]) for v in range(1, sites+1)]


def horn_word(sites, clauses):
    """Forward chaining for clauses with at most one positive literal."""
    heads, missing = [], []
    uses = defaultdict(list)
    for j, row in enumerate(clauses):
        positive = [v for v in row if v > 0]
        if len(positive) > 1:
            raise ValueError("expected Horn clauses")
        heads.append(positive[0] if positive else 0)
        missing.append(len(row)-len(positive))
        for v in row:
            if v < 0:
                uses[-v].append(j)
    ready = deque(j for j, count in enumerate(missing) if not count)
    w = [0]*sites
    while ready:
        head = heads[ready.popleft()]
        if not head:
            return None
        if w[head-1]:
            continue
        w[head-1] = 1
        for j in uses[head]:
            missing[j] -= 1
            if not missing[j]:
                ready.append(j)
    return w


class ProjectedForest:
    def __init__(self, reduced):
        self.reduced = reduced
        self.hubs, self.costs, self.fillings = project_small_components(reduced)
        self.allowed = merge_zero_tests(self.costs)
        self.impossible = bool(reduced.offset) or any(not zeros for zeros in self.allowed.values())
        self.scopes = tuple(sorted(s for s in self.allowed if s))

    def restore(self, hubs):
        word = list(hubs)
        for body, boundary, choices in self.fillings:
            inside = choices[tuple(word[v-1] for v in boundary)]
            for v, bit in zip(body, inside):
                word[v-1] = bit
        return self.reduced.reconstruct(word)

    def cost(self, hubs):
        return self.reduced.offset + sum(table[tuple(hubs[v-1] for v in scope)]
                                         for scope, table in self.costs)

    def clauses(self):
        return [row for s in self.scopes for row in minimal_clauses(s, self.allowed[s])]

    def forest_law(self, order):
        kept = greedy_forest(self.scopes, order)
        scopes = [self.scopes[j] for j in kept]
        return kept, ForestLaw(self.reduced.sites, scopes, tables=[self.allowed[s] for s in scopes])

    def draw(self, rng, order=None):
        if self.impossible:
            return None
        if all(len(s) <= 2 for s in self.scopes):
            w = binary_word(self.reduced.sites, self.clauses())
            return None if w is None else self.restore(w)
        if order is None:
            order = rng.sample(range(len(self.scopes)), len(self.scopes))
        _, law = self.forest_law(order)
        return self.restore(law.sample(rng))

    def renamable_horn_witness(self):
        if self.impossible:
            return None
        rows = self.clauses()
        pairs = [pair for row in rows for pair in combinations(row, 2)]
        gauge = binary_word(self.reduced.sites, pairs)
        if gauge is None:
            raise ValueError("the projected clauses admit no common Horn renaming")
        renamed = [tuple(-v if gauge[abs(v)-1] else v for v in row) for row in rows]
        w = horn_word(self.reduced.sites, renamed)
        return None if w is None else self.restore([x ^ y for x, y in zip(w, gauge)])
