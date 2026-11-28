"""Exact low-degree loss elimination, uniform residual forest draws and native lifts."""

from collections import Counter, defaultdict
from itertools import product

from sampling_a_forest_after_literal_contraction import BITS, ForestLaw, Quotient, greedy_forest, lifted_word
from sampling_a_random_clause_forest import implication_components


def essential_axes(scope, costs):
    """Keep coordinates whose flip changes at least one entry of the loss table."""
    return tuple(v for j, v in enumerate(scope)
                 if any(bits[j] == 0 and value != costs[bits[:j]+(1,)+bits[j+1:]]
                        for bits, value in costs.items()))


def restrict_axes(scope, costs, keep):
    indices = [scope.index(v) for v in keep]
    return {tuple(bits[j] for j in indices): value for bits, value in costs.items()}


class ReducedForest:
    """Minimize one bit in up to two tables, retaining at most three effective neighbors."""

    def __init__(self, sites, clauses, public_order=None):
        quotient = Quotient(sites, clauses)
        self.mapping = quotient.mapping
        self.sites = quotient.sites
        self.costs = {}
        self.incident = defaultdict(set)
        self.offset = 0
        self.history = []
        grouped = defaultdict(Counter)
        for row in clauses:
            mapped = {self.mapping[abs(v)-1] * (1 if v > 0 else -1) for v in row}
            if any(-v in mapped for v in mapped):
                continue
            scope = tuple(sorted(map(abs, mapped)))
            grouped[scope][tuple(int(-v in mapped) for v in scope)] += 1
        for scope in sorted(grouped, key=lambda s: (-len(s), s)):
            self._install(scope, {bits: grouped[scope][bits] for bits in product(BITS, repeat=len(scope))})
        order = tuple(range(1, self.sites+1)) if public_order is None else tuple(public_order)
        if sorted(order) != list(range(1, self.sites+1)):
            raise ValueError('the public order must permute the quotient variables')
        pending = dict.fromkeys(order)
        while True:
            for v in pending:
                if self._eliminate(v):
                    break
            else:
                break
            del pending[v]
        self.remaining = tuple(pending)
        self.scopes = tuple(sorted(self.costs))

    def _drop(self, scope):
        values = self.costs.pop(scope)
        for v in scope:
            self.incident[v].remove(scope)
        return values

    def _install(self, scope, costs):
        if scope in self.costs:
            old = self._drop(scope)
            costs = {bits: value+old[bits] for bits, value in costs.items()}
        floor = min(costs.values())
        self.offset += floor
        keep = essential_axes(scope, costs)
        if not keep:
            return
        costs = {bits: value-floor for bits, value in costs.items()}
        if keep != scope:
            self._install(keep, restrict_axes(scope, costs, keep))
            return
        self.costs[scope] = costs
        for v in scope:
            self.incident[v].add(scope)

    def _eliminate(self, v):
        neighborhood = self.incident[v]
        if len(neighborhood) > 2:
            return False
        boundary = tuple(sorted({i for scope in neighborhood for i in scope if i != v}))
        minima, choices = {}, {}
        for bits in product(BITS, repeat=len(boundary)):
            pins = dict(zip(boundary, bits))
            pair = []
            for b in BITS:
                pins[v] = b
                pair.append(sum(self.costs[s][tuple(pins[i] for i in s)] for s in neighborhood))
            minima[bits] = min(pair)
            choices[bits] = int(pair[1] < pair[0])
        keep = essential_axes(boundary, minima)
        if len(keep) > 3:
            return False
        self.history.append((v, boundary, choices))
        for scope in tuple(neighborhood):
            self._drop(scope)
        self._install(keep, restrict_axes(boundary, minima, keep))
        return True

    def reconstruct(self, word):
        result = list(word)
        for v, boundary, choices in reversed(self.history):
            result[v-1] = choices[tuple(result[i-1] for i in boundary)]
        return lifted_word(result, self.mapping)

    def law(self, order):
        kept = greedy_forest(self.scopes, order)
        scopes = [self.scopes[j] for j in kept]
        allowed = [{bits for bits, value in self.costs[s].items() if value == 0} for s in scopes]
        # Unused positions are independent fair placeholders, overwritten during reconstruction.
        return kept, ForestLaw(self.sites, scopes, tables=allowed)


def protected_cells(k, switches=768, branches=10, links=None):
    """A connected satisfiable input whose signed quotient already has minimum table degree three."""
    if k < 3 or switches < 3 or switches % 3 or branches < 1:
        raise ValueError('need a cycle, a nonempty partition into triples and at least one attachment')
    rows, cells = [], []
    following = 1
    for _ in range(k):
        a, left, right = range(following, following+3)
        sites = tuple(range(following+3, following+3+switches))
        following += 3+switches
        for c in sites:
            rows.extend(((a, left, c), (a, right, -c)))
        rows.extend(tuple(sites[j:j+3]) for j in range(0, switches, 3))
        for hub in (a, left, right):
            for _ in range(branches):
                u, v, w, t = range(following, following+4)
                following += 4
                rows.extend(((-hub, u), (-u, v, -w), (-u, w, -t), (-u, t, -v), (v, w, t)))
        cells.append((a, left, right, sites))
    if links is None:
        links = [(j, (j+1) % k) for j in range(k)]
    rows.extend((-cells[i][0], -cells[j][0]) for i, j in links)
    return rows, cells


def square_links(side):
    return [(i*side+j, (i+di)*side+j+dj)
            for i, j in product(range(side), repeat=2) for di, dj in ((1, 0), (0, 1))
            if i+di < side and j+dj < side]


def project_small_components(reduced):
    """Return hub costs and minimizing fillings of every bounded off-hub component."""
    hubs = {v for v in reduced.remaining if len(reduced.incident[v]) >= 5}
    unseen = set(reduced.remaining)-hubs
    tests = [(s, reduced.costs[s]) for s in reduced.scopes if set(s) <= hubs]
    choices = []
    while unseen:
        start = unseen.pop()
        members, stack, scopes = {start}, [start], set()
        while stack:
            here = stack.pop()
            scopes.update(reduced.incident[here])
            neighbors = {v for s in reduced.incident[here] for v in s if v in unseen}
            unseen.difference_update(neighbors)
            members.update(neighbors)
            stack.extend(neighbors)
        body = tuple(sorted(members))
        boundary = tuple(sorted({v for s in scopes for v in s if v in hubs}))
        if len(body) > 4 or len(boundary) > 3:
            raise ValueError('a complementary component exceeds the tested size')
        costs, fills = {}, {}
        for outer in product(BITS, repeat=len(boundary)):
            pins = dict(zip(boundary, outer))
            for inner in product(BITS, repeat=len(body)):
                pins.update(zip(body, inner))
                loss = sum(reduced.costs[s][tuple(pins[v] for v in s)] for s in scopes)
                if outer not in costs or loss < costs[outer]:
                    costs[outer], fills[outer] = loss, inner
        tests.append((boundary, costs))
        choices.append((body, boundary, fills))
    return hubs, tests, choices


def component_witness(reduced):
    """Enumerate small components off high-degree sites and solve their projected binary tests."""
    hubs, tests, choices = project_small_components(reduced)
    clauses = []
    for scope, costs in tests:
        bad = {bits: int(value > 0) for bits, value in costs.items()}
        active = essential_axes(scope, bad)
        if len(active) > 2:
            raise ValueError('a projected feasibility condition needs more than two variables')
        for bits, forbidden in restrict_axes(scope, bad, active).items():
            if forbidden:
                if not active:
                    return None
                clauses.append(tuple(-v if bit else v for v, bit in zip(active, bits)))
    components = implication_components(reduced.sites, clauses)
    if reduced.offset or any(components[v] == components[-v] for v in hubs):
        return None
    word = [int(components[v] > components[-v]) for v in range(1, reduced.sites+1)]
    for body, boundary, fills in choices:
        for site, bit in zip(body, fills[tuple(word[v-1] for v in boundary)]):
            word[site-1] = bit
    return reduced.reconstruct(word)
