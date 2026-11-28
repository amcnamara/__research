"""Exact passive-sector sampling on packet-ordered bounded-occurrence sources."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property, lru_cache
from itertools import product
from math import isqrt, lcm
from random import SystemRandom

from interior_selector_marginal import IDENTITY, W, bridge, mul, private
from physical_cycle_wall_locations import packet
from sampler_local_views import mgg_edges
from signed_expander_passive_escape import matrix_product, regular_double


def bits(value, sites):
    return tuple(int(v in value) for v in sites)


def trace(mat):
    return sum(mat[i][i] for i in range(3))


def weighted_index(weights, rng):
    total = sum(weights)
    if isinstance(total, Fraction):
        denominator = lcm(*(w.denominator for w in weights))
        weights = [w.numerator*(denominator//w.denominator) for w in weights]
        total = sum(weights)
    draw = rng.randrange(total)
    for i, weight in enumerate(weights):
        if draw < weight:
            return i
        draw -= weight
    raise AssertionError("invalid weight table")


def coin(probability, rng):
    if not 0 <= probability <= 1:
        raise ValueError("component lies outside its declared envelope")
    return rng.randrange(probability.denominator) < probability.numerator


@dataclass(frozen=True)
class Block:
    kind: str
    sites: tuple
    required_parity: int = 1
    negative: tuple = ()

    def control_values(self, support):
        values = bits(support, self.sites)
        if self.kind == "clause":
            first, second, third = (bit ^ sign for bit, sign in zip(values[:3], self.negative))
            return values[3], first, int(second or third)
        if self.kind == "work" and self.required_parity == 0:
            first, second, positive_selector, negative_selector = values
            return first, 1 - second, positive_selector, negative_selector
        return values

    def options(self, values, repeat, coupling):
        if self.kind == "pin":
            x, t = values
            return [(int(t or not x),) * repeat]
        if self.kind == "reward":
            t, = values
            return [(int(t or not y),) * repeat for y in range(2)]
        if self.kind == "equality":
            s, t = values
            return [(int(not s or t),) * (coupling * repeat)
                    + (int(not t or s),) * (coupling * repeat)]
        if self.kind == "probe":
            return [values]
        if self.kind == "clause":
            selector, first, tail = values
            return [tuple(c for c in packet(selector, gate, first, tail) for _ in range(repeat))
                    for gate in range(2)]
        x, y, s, t = values
        return [tuple(c for c in packet(s, g, x, y) + packet(t, h, 1-x, 1-y)
                      for _ in range(repeat)) for g, h in product(range(2), repeat=2)]


class PacketRing:
    def __init__(self, n, raw_edges, selector_count, selector_edges, repeat, coupling, spacer,
                 raw_parities=None):
        works = []
        if raw_parities is None:
            signed_edges = ((edge, 1) for edge in raw_edges)
        else:
            signed_edges = zip(raw_edges, raw_parities, strict=True)
        for j, ((u, v), parity) in enumerate(signed_edges):
            if parity not in (0, 1):
                raise ValueError("a raw edge requires equality or inequality")
            works.append(Block("work", (u, v, 2*n+2*j, 2*n+2*j+1), parity))
        self._assemble(n, works, selector_count, selector_edges, repeat, coupling, spacer)

    def _assemble(self, n, works, selector_count, selector_edges, repeat, coupling, spacer):
        self.n, self.N = n, selector_count
        self.repeat, self.coupling, self.spacer = repeat, coupling, spacer
        self.blocks = [Block("pin", (i, n+i)) for i in range(n)] + works
        self.blocks.extend(Block("reward", (n+i,)) for i in range(selector_count))
        self.blocks.extend(Block("equality", (n+i, n+j)) for i, j in selector_edges)
        self.blocks.append(Block("probe", (n,)))
        self.cut_start = n + selector_count
        size = self.cut_start + len(self.blocks)
        adjacency = [set() for _ in range(size)]
        for j, block in enumerate(self.blocks):
            group = set(block.sites)
            group.update((self.cut_start+j, self.cut_start+(j-1) % len(self.blocks)))
            for v in group:
                adjacency[v].update(group - {v})
        self.ports = tuple(tuple(sorted(row)) for row in adjacency)
        self.floor = W**spacer - 1
        self.closed = [[self.floor]*3 for _ in range(3)]
        self.opened = [[[3*int((i-j-d) % 3 == 0) for j in range(3)]
                        for i in range(3)] for d in range(2)]

    @cached_property
    def reference(self):
        return self.mass(frozenset())

    @classmethod
    def double(cls, side, repeat, coupling, spacer):
        n, edges = regular_double(side)
        selector_side = isqrt(n+2*len(edges)-1)+1
        return cls(n, edges, selector_side**2, mgg_edges(selector_side), repeat, coupling, spacer)

    @classmethod
    def from_clauses(cls, n, clauses, repeat, coupling, spacer):
        """One packet per signed DIMACS clause of width 1–3. Each site may meet six packets."""
        if n < 1:
            raise ValueError("the raw source needs at least one site")
        works = []
        occurrence = [0] * n
        for j, clause in enumerate(clauses):
            row = tuple(clause)
            if not 1 <= len(row) <= 3 or any(not 1 <= abs(v) <= n for v in row):
                raise ValueError("a clause needs one to three signed raw site numbers")
            row += (row[-1],) * (3-len(row))
            sites = tuple(abs(v)-1 for v in row)
            for site in set(sites):
                occurrence[site] += 1
            works.append(Block("clause", sites + (2*n+j,), negative=tuple(v < 0 for v in row)))
        if max(occurrence) > 6:
            raise ValueError("a raw site occurs in more than six distinct clause packets")
        side = isqrt(n+len(works)-1)+1
        ring = cls.__new__(cls)
        ring._assemble(n, works, side**2, mgg_edges(side), repeat, coupling, spacer)
        return ring

    @lru_cache(maxsize=512)
    def local_tables(self, kind, values):
        options = Block(kind, ()).options(values, self.repeat, self.coupling)
        internal = bridge(self.spacer)
        tables = []
        for controls in options:
            factors = [mul(private(c), internal) for c in controls[:-1]]
            factors.append(private(controls[-1], probe=kind == "probe"))
            tables.append(matrix_product(factors))
        return options, tables

    def mass(self, support, summed_cuts=False):
        factors = []
        for j, block in enumerate(self.blocks):
            _, tables = self.local_tables(block.kind, block.control_values(support))
            total = [[sum(tab[a][b] for tab in tables) for b in range(3)] for a in range(3)]
            demand = int(block.kind == "probe")
            if summed_cuts:
                connector = bridge(self.spacer, demand)
            elif self.cut_start+j in support:
                connector = self.opened[demand]
            else:
                connector = self.closed
            factors.append(mul(total, connector))
        return trace(matrix_product(factors))

    def activity(self, support):
        changed = sum(self.n <= v < self.cut_start for v in support)
        if 2*changed > self.N:
            return Fraction(0)
        return Fraction(self.mass(support), self.reference)

    def complete(self, support, rng):
        """First condition packet auxiliaries, then draw every physical ternary site."""
        choices, sums = [], []
        for block in self.blocks:
            vals = block.control_values(support)
            controls, tables = self.local_tables(block.kind, vals)
            boundary = bridge(self.spacer, int(block.kind == "probe"))
            choices.append((controls, [mul(t, boundary) for t in tables]))
            sums.append([[sum(t[a][b] for t in choices[-1][1]) for b in range(3)] for a in range(3)])
        tail = suffixes(sums)
        prefix, auxiliaries, physical = IDENTITY, [], []
        for j, (controls, tables) in enumerate(choices):
            index = weighted_index([trace(mul(mul(prefix, t), tail[j+1])) for t in tables], rng)
            prefix = mul(prefix, tables[index])
            kind = self.blocks[j].kind
            if kind == "work":
                auxiliaries.extend(divmod(index, 2))
            elif kind in ("clause", "reward"):
                auxiliaries.append(index)
            for c in controls[index]:
                physical.append(private(c, probe=kind == "probe"))
                physical.extend(bridge(1) for _ in range(self.spacer-1))
                physical.append(bridge(1, int(kind == "probe")))
        suffix = suffixes(physical)
        root = weighted_index([suffix[0][i][i] for i in range(3)], rng)
        colors, current = [], root
        for j, table in enumerate(physical):
            colors.append(current)
            current = weighted_index([table[current][b]*suffix[j+1][b][root] for b in range(3)], rng)
        assert current == root
        return bits(support, range(self.n)), bits(support, range(self.n, self.cut_start)), auxiliaries, colors

    def sample(self, rng=None, tie_phase=None, *, raw_pins=None):
        """Draw the passive law, optionally fixing zero-indexed raw sites to supplied bits."""
        rng = SystemRandom() if rng is None else rng
        center = frozenset()
        activity = self.activity
        if raw_pins:
            if any(i < 0 or i >= self.n or b not in (0, 1) for i, b in raw_pins.items()):
                raise ValueError("raw pins must map raw site indices to bits")
            pinned = frozenset(raw_pins)
            center = frozenset(i for i, b in raw_pins.items() if b)
            empty = self.mass(center)

            def activity(component):
                selectors = sum(self.n <= v < self.cut_start for v in component)
                if pinned.intersection(component) or 2*selectors > self.N:
                    return Fraction(0)
                return Fraction(self.mass(center | component), empty)

        while True:
            occupied = perfect_gas(self.ports, activity, Fraction(1, 128*W), rng)
            support = center.union(*occupied)
            doubled = 2*sum(self.n <= i < self.cut_start for i in support)
            if doubled < self.N:
                return self.complete(support, rng)
            if doubled == self.N:
                selectors = bits(support, range(self.n, self.cut_start))
                if tie_phase is None or tie_phase(selectors) == 0:
                    return self.complete(support, rng)


def suffixes(tables):
    suffix = [IDENTITY] * (len(tables)+1)
    for j in range(len(tables)-1, -1, -1):
        suffix[j] = mul(tables[j], suffix[j+1])
    return suffix


def canonical_word(ports, root, component):
    seen, walk, stack = {root}, [], [(root, 0)]
    while stack:
        site, offset = stack[-1]
        if offset == len(ports[site]):
            stack.pop()
            if stack:
                walk.append(ports[site].index(stack[-1][0]))
            continue
        stack[-1] = (site, offset+1)
        neighbor = ports[site][offset]
        if neighbor in component and neighbor not in seen:
            seen.add(neighbor)
            walk.append(offset)
            stack.append((neighbor, 0))
    return tuple(walk)


def draw_map(ports, activity, r, rng):
    root = rng.randrange(len(ports))
    if rng.randrange(2) == 0:
        return root, None
    degree = max(2, max(map(len, ports)))
    ratio = degree**2 * r
    if not coin(r/(1-ratio), rng):
        return None, None
    k = 1
    while coin(ratio, rng):
        k += 1
        if k > len(ports):
            return None, None
    word = tuple(rng.randrange(degree) for _ in range(2*(k-1)))
    site, seen = root, {root}
    for port in word:
        if port >= len(ports[site]):
            return None, None
        site = ports[site][port]
        seen.add(site)
    component = frozenset(seen)
    if len(seen) != k or canonical_word(ports, root, component) != word:
        return None, None
    return (None, component) if coin(activity(component)/r**k, rng) else (None, None)


def closed_neighborhood(ports, component):
    return set(component).union(*(ports[v] for v in component))


def advance(ports, state, instruction):
    unseen, possible, certain = state
    erase, birth = instruction
    if erase is not None:
        unseen.discard(erase)
        possible.difference_update([c for c in possible if erase in c])
        certain.difference_update([c for c in certain if erase in c])
    elif birth is not None:
        zone = closed_neighborhood(ports, birth)
        if any(zone.intersection(c) for c in certain):
            return
        if not zone.intersection(unseen) and not any(zone.intersection(c) for c in possible):
            certain.add(birth)
        possible.add(birth)


def perfect_gas(ports, activity, r, rng):
    history = []
    while True:
        extra = [draw_map(ports, activity, r, rng) for _ in range(max(1, len(history)))]
        history = extra + history
        state = (set(range(len(ports))), set(), set())
        for instruction in history:
            advance(ports, state, instruction)
        unseen, possible, certain = state
        if not unseen and possible == certain:
            return certain
