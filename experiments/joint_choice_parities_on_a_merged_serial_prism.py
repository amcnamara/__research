"""One-sided viability of projected signed choices and an exact two-name draw.

Only a nonzero requested coefficient certifies survival. A zero or erased trial
is a miss, never a certificate of absence.
"""
from fractions import Fraction as F

import networkx as nx

from a_reused_parity_on_merged_serial_prism_choices import (
    separate, matching, edge, Outside, WorklistGuard)
from conditional_implication_moments import solve_gf2
from exact_pair_after_one_transposed_serial_prism_successor import (
    ActivatedSignals, SignedPaths, RestrictedCells, powered_pair, require)
from known_parent_xor_gas import scaled_coin, coin
from learning_nonplanar_pfaffian_signs_only_on_the_measured_prism_sector import (
    Labels, binary_moments)
from paying_for_blue_fork_search_in_a_serial_prism import zero_run
from recovering_mixed_fork_starts_from_a_merged_prism_guard import project


def reduce_row(basis, mask, bit, keep=0):
    """Return 0 for dependence, 1 for independence and -1 for contradiction."""
    while mask:
        i = ((mask & ~keep) or mask).bit_length()-1
        if i not in basis:
            basis[i] = mask, bit
            return 1
        other, rhs = basis[i]
        mask ^= other
        bit ^= rhs
    return -bit


def parity_rows(gate, rows):
    keep = sum(1 << (x-1) for x in gate.taps)
    pivots = {}
    for m, c in rows:
        if reduce_row(pivots, m, c, keep) < 0:
            return None
    table = [row for row in pivots.values() if not row[0] & ~keep]

    graph = gate.graph
    order = {e: j for j, e in enumerate(sorted(edge(*e) for e in graph.edges))}
    pivots = {}
    for v in graph:
        m = sum(1 << order[edge(u, v)] for u in graph[v])
        if reduce_row(pivots, m, 1) < 0:
            return None

    tags = dict.fromkeys(order, 0)
    target = rank = 0
    for mask, bit in table:
        m = 0
        for x, (u, v, t) in gate.taps.items():
            if mask >> (x-1) & 1:
                m ^= 1 << order[edge(u, v)]
                bit ^= t
        status = reduce_row(pivots, m, bit)
        if status < 0:
            return None
        if status:
            # Keep the original coordinates of independent rows.
            for e, i in order.items():
                if m >> i & 1:
                    tags[e] ^= 1 << rank
            target |= bit << rank
            rank += 1
    return len(table), rank, tags, target


class Sector:
    """Existence only. The multiplicities of restored patterns enter later."""
    def __init__(self, scopes, *, multiple=1):
        self.names = set().union(*scopes)
        choices, self.rows = separate(scopes)
        self.impossible = True
        stats = {}
        if matching(choices, stats) is None:
            return
        self.gate = stats["gate"]
        answer = parity_rows(self.gate, self.rows)
        if answer is None:
            return
        self.raw_rank, self.rank, self.tags, self.target = answer
        n = len(self.gate.graph)
        if self.rank > multiple*max(1, n.bit_length()):
            raise Outside("excess parity rank after projection")
        self.impossible = False
        self.ring = Labels(n, self.rank) if self.rank else None

    def _moments(self, sites, b, rng):
        index = {x: j for j, x in enumerate(sites)}
        links = [e for e in self.tags if e[0] in index and e[1] in index]
        edges = [(index[u], index[v]) for u, v in links]
        vals = binary_moments(self.ring, len(sites), edges,
                              [self.tags[e] for e in links],
                              [rng.getrandbits(self.ring.bits) for _ in links], (), b)
        if vals is None or not vals[0]:
            return None
        return next(e for e, x in zip(links, vals[1:-1], strict=True)
                    if sites[0] in e and x)

    def trial(self, rng):
        if self.impossible:
            return False
        return not self.rank or self._moments(
            sorted(self.gate.graph), self.target, rng) is not None

    def restore(self, pairs):
        require(nx.is_perfect_matching(self.gate.graph, pairs), "not a matching")
        mate = {x:y for a, b in pairs for x, y in ((a, b), (b, a))}
        pins = self.gate.values(mate)
        z = solve_gf2(self.rows+[(1 << (x-1), b) for x, b in pins.items()])
        require(z is not None, "wrong sector")
        return {x: z >> (x-1) & 1 for x in self.names}

    def try_word(self, rng):
        """Optional checked lift. A miss returns None even on some YES trials."""
        if self.impossible:
            return None
        if not self.rank:
            return self.restore(nx.max_weight_matching(
                self.gate.graph, maxcardinality=True))
        sites = sorted(self.gate.graph)
        b = self.target
        pairs = set()
        while sites:
            e = self._moments(sites, b, rng)
            if e is None:
                if not pairs:
                    return None
                # After a certified deletion the residual sector is nonempty.
                continue
            pairs.add(e)
            b ^= self.tags[e]
            sites = [v for v in sites if v not in e]
        require(not b, "wrong syndrome at end of extraction")
        return self.restore(pairs)


def cases(rule, *, multiple=1):
    found = []
    def collect(scopes, stats):
        found.append(Sector(scopes, multiple=multiple))
        # No backtrace requested here. Retain even the untested later patterns.
        return None

    for rows, *_ in rule.cells:
        project(rows, rule.p, {}, collect)
    return tuple(found)


def restricted_weights(rule):
    """Totals for the decision-only charge. Only valid after a positive trial."""
    debt = rule.advance
    T = 1+rule.constants+debt
    yield T
    for i, core in rule.groups():
        step = rule.mass(i, core)-debt
        require(step >= 0, "group too small")
        debt = 0
        T += step
        if step:
            yield T
    require(not debt, "false positive on a claimed one-sided test")


class OneSidedFloor:
    def __init__(self, rule, hit):
        self.rule = rule
        self.hit = hit
        self.d = len(rule.p.names)+2
        self.beta = F(1, 1 << self.d)
        self.base = F(1, 1+rule.constants)

    def shifted(self, rng):
        """Only after a hit. Return the marked bit outside the baseline part."""
        slack = 1-self.beta
        lo = self.beta*self.base
        for total in restricted_weights(self.rule):
            now = F(1, total)-lo
            require(0 < now <= slack, "threshold outside conditional region")
            if not coin(now/slack, rng):
                return 1
            slack = now
        return 0

    def use_shift(self, rng):
        if not any(self.hit(rng) for _ in range(self.d)):
            return False
        # Given YES, miss probability is at most 1/16.
        while zero_run(rng, self.d):
            if not all(scaled_coin(F(2), lambda: not self.hit(rng), F(1, 2), rng)
                       for _ in range(self.d)):
                return False
        return True

    def draw(self, rng):
        if self.use_shift(rng):
            return self.shifted(rng)
        return int(not coin(self.base, rng))


class RankedPair:
    """On a genuine received single-merge instance with a signed serial source."""
    def __init__(self, rec, *, multiple=1):
        self.rec = rec
        old = rec.edit.record
        self.guard = WorklistGuard(old, allow_rail_first=True)
        paths = SignedPaths(self.guard.clauses)
        signals = ActivatedSignals(self.guard)
        self.patterns = tuple(signals.equality(old, rec.edit.pair))
        self.rule = RestrictedCells(paths, self.patterns)
        self.first = self.rule.acquire()
        self.sectors = () if self.first else cases(self.rule, multiple=multiple)
        self.floor = OneSidedFloor(self.rule, self.hit)

    def hit(self, rng):
        return self.first is not None or any(s.trial(rng) for s in self.sectors)

    def draw(self, rng):
        return powered_pair(self.floor.draw, self.rec, rng, 524643, 27,
                            2*self.rec.law.N+31)
