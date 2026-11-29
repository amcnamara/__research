"""Perfect native completion on arbitrary SAT incidence graphs with fixed matching guards."""

from dataclasses import dataclass
from fractions import Fraction
from math import prod
from random import SystemRandom

from binary_guard_marginal_on_reordered_matching_covers import GuardFiber, pin_table
from sampling_the_full_weighted_guard_cover import Elimination, NativeGuard, bit_index


BETA = 256
CLAUSE_SCALE = 1 << (28*BETA)
MARK_DENOMINATOR = (1 << (BETA-29))+1
EXCESS = CLAUSE_SCALE >> (BETA-29)


@dataclass(frozen=True)
class CrossClause:
    index: int
    sites: tuple
    blocks: tuple
    inactive: tuple
    active: tuple

    def value(self, word, active):
        return (self.active if active else self.inactive)[bit_index(self.sites, word)]

    @property
    def cutoff_size(self):
        return EXCESS

    def cutoff(self, word):
        return self.value(word, False)-CLAUSE_SCALE


def active_matching(rows, bits, n):
    """Group a greedy disjoint set of active triples. Repeated internal rows are absorbed too."""
    used = set()
    groups = []
    for j, row in enumerate(rows):
        names = tuple(abs(v) for v in row)
        if (bits >> (n+j)) & 1 and used.isdisjoint(names):
            groups.append(names)
            used.update(names)
    groups.extend((v,) for v in range(1, n+1) if v not in used)
    return tuple(groups)


def last_update(time, block, count):
    return time-1-(time-1-block) % count


def append_inactive_path(rows, n, extra_rows):
    """Keep the old clauses active and attach a connected inactive path at an even-degree old name."""
    if type(extra_rows) is not int or extra_rows < 1:
        raise ValueError("expected at least one inactive attachment row")
    rows = tuple(map(tuple, rows))
    degrees = [0]*(n+1)
    for row in rows:
        for x in row:
            degrees[abs(x)] += 1
    attachment = next((v for v in range(1,n+1) if degrees[v] > 0 and degrees[v] % 2 == 0), None)
    if attachment is None:
        raise ValueError("this splice uses an even-degree old lane")
    root = n+1
    previous = root
    last = root
    padding = []
    for _ in range(extra_rows-1):
        successor = last+1
        last += 2
        padding.append((previous, successor, last))
        previous = successor
    last += 1
    padding.append((attachment, root, last))
    guard = ((1 << n)-1) | (((1 << len(rows))-1) << last)
    return rows+tuple(padding), last, guard, attachment


class MostlyInactiveGuard:
    """All coordinates are native. Optional blocks partition the signed formula's old names."""

    def __init__(self, rows, n, guard_word, *, blocks=None):
        self.native = native = NativeGuard(rows, n, BETA)
        self.mark_denominator = MARK_DENOMINATOR
        self.fiber = fiber = GuardFiber(native, guard_word)
        rows = native.parent.original
        if blocks is None:
            blocks = active_matching(rows, guard_word, n)
        self.blocks = tuple(tuple(group) for group in blocks)
        if (not all(self.blocks) or sorted(v for group in self.blocks for v in group) != list(range(1, n+1))):
            raise ValueError("each old name must occur in exactly one nonempty block")
        belongs = {site-1:i for i,group in enumerate(self.blocks) for v in group for site in native.parent.copies[v]}
        tables = [[] for _ in self.blocks]
        positions = [set() for _ in self.blocks]
        literal_tables = {tab.sites: tab for tab in native.tables if len(tab.sites) == 4}
        cross = {}
        self.active_cross = []
        for j, (_, external, _) in enumerate(native.local):
            g, *sites = external
            if g != fiber.guard_sites[n+j]:
                raise ArithmeticError("clause guard has the wrong emitted address")
            owners = tuple(sorted({belongs[u] for u in sites}))
            if len(owners) == 1:
                continue
            raw = literal_tables[external]
            off = pin_table(raw, {g}, 0)
            on = pin_table(raw, {g}, 1 << g)
            if not all(CLAUSE_SCALE <= v <= CLAUSE_SCALE+EXCESS for v in off.weights):
                raise ArithmeticError("inactive clause exceeded its native envelope")
            factor = CrossClause(j, tuple(sites), owners, off.weights, on.weights)
            cross[off.sites] = factor
            if (guard_word >> (n+j)) & 1:
                self.active_cross.append(factor)
        self.cross = tuple(cross.values())
        self.incident = [[] for _ in self.blocks]
        for factor in self.cross:
            for i in factor.blocks:
                self.incident[i].append(factor)
        self.constant = 1
        for tab in fiber.tables:
            if tab.sites in cross:
                continue
            if not tab.sites:
                self.constant *= tab.weights[0]
                continue
            owners = {belongs[v] for v in tab.sites}
            if len(owners) != 1:
                raise ArithmeticError("a cross-block contact escaped the literal tables")
            i, = owners
            tables[i].append(tab)
            positions[i].update(tab.sites)
        largest = max(map(len,self.incident))
        if 3*largest >= MARK_DENOMINATOR:
            raise ValueError("the supplied partition exceeds the certified backward read bound")
        self.offspring_bound = Fraction(2*largest, MARK_DENOMINATOR-largest)
        self.orders = [tuple(sorted(group)) for group in positions]
        self.base = [Elimination(tabs, order) for tabs,order in zip(tables,self.orders,strict=True)]

    def independent_word(self, block, rng):
        plan = self.base[block]
        word = 0
        for step in reversed(plan.steps):
            low, high = step.masses(word, plan.multiply, plan.one)
            if rng.randrange(low+high) < high:
                word |= 1 << step.site
        return word

    def update_map(self, block, rng):
        """Draw all candidates through the first candidate with no marked factor."""
        candidates = []
        parents = set()
        while True:
            proposed = self.independent_word(block, rng)
            marks = []
            for clause in self.incident[block]:
                if rng.randrange(self.mark_denominator) == 0:
                    marks.append((clause, rng.randrange(clause.cutoff_size)))
                    parents.update(clause.blocks)
            candidates.append((proposed, tuple(marks)))
            if not marks:
                parents.discard(block)
                return tuple(candidates), tuple(sorted(parents))

    @staticmethod
    def resolve(candidates, exterior):
        for word, marks in candidates:
            if all(cut < clause.cutoff(exterior | word) for clause,cut in marks):
                return word
        raise ArithmeticError("a native heat-bath map missed its unconditional candidate")

    def _past(self, rng, roots, fixed):
        """Resolve the requested blocks, with any specified block words held fixed."""
        count = len(self.blocks)
        pending = list(roots)
        history = {}
        while pending:
            time = pending.pop()
            if time in history:
                continue
            block = time % count
            if block in fixed:
                candidates, parents = ((fixed[block], ()),), ()
            else:
                candidates, parents = self.update_map(block, rng)
            previous = tuple(last_update(time, j, count) for j in parents)
            history[time] = candidates, previous
            pending.extend(previous)
        values = {}
        for time in sorted(history):
            candidates, previous = history[time]
            exterior = sum(values[t] for t in previous)
            values[time] = self.resolve(candidates, exterior)
        return self.fiber.pinned_word | sum(values[i] for i in roots)

    def outer_word(self, rng):
        """Sample with cross-block clauses inactive, keeping the actual internal clause guards."""
        return self._past(rng, range(len(self.blocks)), {})

    def draw(self, rng=None):
        rng = SystemRandom() if rng is None else rng
        while True:
            word = self.outer_word(rng)
            if all(rng.randrange(4*c.value(word, False)) < c.value(word, True)
                   for c in self.active_cross):
                return self.native.complete(word, rng)

    def independent_mass(self):
        """Integer partition after replacing all cross-block clauses by their ground scalar."""
        return self.constant * CLAUSE_SCALE**len(self.cross) * prod(p.integer_lower for p in self.base)
