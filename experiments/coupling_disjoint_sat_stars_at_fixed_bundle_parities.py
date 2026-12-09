"""Couple parity fibers along received stars and derandomize their exact native loss."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache, partial
from math import comb

import networkx as nx

from canceling_unobserved_star_components_in_activity_polynomials import indices
from repairing_named_parity_fibers_at_the_original_sat_verifier import NativeParityRepair


def independent_bank_bound(partners):
    """Worst two-free or one-free local mean when all named group parities are fixed."""
    base = 2 ** partners
    counts = [comb(15, j) * (base - 1) ** (15 - j) for j in range(16)]
    unrestricted = sum(min(i, j) * a * b for i, a in enumerate(counts)
                       for j, b in enumerate(counts))
    return Fraction(unrestricted + (base - 1) * comb(28, 14), base ** 30)


TWO_FREE = independent_bank_bound(2)
ONE_FREE = independent_bank_bound(1)


@lru_cache(maxsize=8192)
def _tails(factors):
    """Tail masses for a bank whose row polynomials count intact and failed cases."""
    coefficients = [1]
    for intact, failed in factors:
        if not intact and not failed:
            return (0,) * len(factors)
        coefficients.append(0)
        for j in range(len(coefficients) - 1, 0, -1):
            coefficients[j] = intact * coefficients[j] + failed * coefficients[j-1]
        coefficients[0] *= intact
    total = 0
    tails = []
    for mass in reversed(coefficients[1:]):
        total += mass
        tails.append(total)
    return tuple(tails)


def star_mean(rows, blocks, target, known, value):
    """Exact mean after fixing any prefixes of two independent uniform parity words.

    Each row has (one-hot left coordinate, its vulnerable bit, one-hot right
    coordinate, its vulnerable bit). Rows of the first pivot bank come first.
    """
    missing = [block & ~known for block in blocks]
    signs = [(-1 if (p ^ ((value & known & block).bit_count() & 1)) else 1)
             for block, p in zip(blocks, target, strict=True)]
    if any(not mask and sign < 0 for mask, sign in zip(missing, signs, strict=True)):
        raise ValueError("fixed bits violate the requested parity")
    types = []
    for i, a, j, b in rows:
        free = int(bool(i & missing[0])) | (2 * bool(j & missing[1]))
        eligible = (free & 1 or bool(i & value) == a) and (free & 2 or bool(j & value) == b)
        types.append((free, bool(eligible), free & (int(a) | (2 * int(b)))))
    half = len(rows) // 2
    numerator = 0
    for mask in range(4):
        if any(mask & (1 << k) and not part for k, part in enumerate(missing)):
            continue
        factors = []
        for free, eligible, vulnerable_ones in types:
            mass = 0 if mask & free else 1 << free.bit_count()
            failed = (-1) ** ((mask & vulnerable_ones).bit_count()) if eligible else 0
            factors.append((mass - failed, failed))
        left = _tails(tuple(sorted(factors[:half])))
        right = _tails(tuple(sorted(factors[half:])))
        sign = (signs[0] if mask & 1 else 1) * (signs[1] if mask & 2 else 1)
        numerator += sign * sum(x * y for x, y in zip(left, right, strict=True))
    return Fraction(numerator, 1 << sum(part.bit_count() for part in missing))


@dataclass
class CoupledWord:
    canonical: int
    physical: dict
    loss: int
    mean: Fraction
    bound: Fraction
    matched: tuple
    contacts: tuple
    plans: tuple = ()


@dataclass(frozen=True)
class PairPlan:
    groups: tuple
    addresses: tuple
    mapping: tuple
    priced_rows: tuple = ()
    price: Fraction = Fraction()


def chosen_bank_mean(rows, block, parity, known, value):
    """Price vulnerable literals on one or two coordinates of a single parity word."""
    missing = block & ~known
    target = parity ^ ((value & known & block).bit_count() & 1)
    if not missing and target:
        raise ValueError("fixed bits violate the requested parity")
    quarters = 0
    for i, a, j, b in rows:
        if i == j and a != b:
            continue
        support = i | j
        vulnerable = (i if a else 0) | (j if b else 0)
        if (vulnerable ^ value) & support & known:
            continue
        unknown = support & missing
        units = 4 >> unknown.bit_count()
        if missing and unknown == missing:
            if (vulnerable & missing).bit_count() % 2 != target:
                continue
            units *= 2
        quarters += units
    return Fraction(quarters, 4)


class MatchedFiberRepair:
    def __init__(self, native, addresses, centers, *, flipped=0):
        self.named = NativeParityRepair(native, addresses, centers, flipped=flipped)
        self.native = native
        self.groups = defaultdict(int)
        for site, group in self.named.group.items():
            self.groups[group] |= 1 << site
        position = {name: i for i, name in enumerate(native.sites)}
        banks = defaultdict(list)
        for pivot, a, b in native.checks.model.rows:
            i, j = position[abs(a)], position[abs(b)]
            if self.named.group[i] > self.named.group[j]:
                i, j, a, b = j, i, b, a
            banks[abs(pivot)].append((pivot < 0, i, int(a > 0), j, int(b > 0)))
        self.rows = []
        for pivot in native.checks.pivots:
            entries = sorted(banks[pivot])
            if [e[0] for e in entries] != [False] * 15 + [True] * 15:
                raise ValueError("each received pivot needs two fifteen-row banks")
            self.rows.append(tuple(entry[1:] for entry in entries))
        multiplicity = Counter(self.named.rosters)
        graph = nx.Graph()
        for k, (u, v) in enumerate(self.named.rosters):
            if u in self.named.free and v in self.named.free and multiplicity[u, v] == 1:
                graph.add_edge(u, v, address=k)
        matching = nx.max_weight_matching(graph, maxcardinality=True)
        self.matched = tuple(sorted(graph[u][v]["address"] for u, v in matching))

    def single_plan(self, k, parity):
        u, v = self.named.rosters[k]
        mapping = [(i, j, 1 ^ a ^ b) for i, a, j, b in self.rows[k]]
        if sum(s for _, _, s in mapping) % 2 != parity[u] ^ parity[v]:
            i, j, s = mapping[-1]
            mapping[-1] = (i, j, 1 ^ s)
        return PairPlan((u, v), (k,), tuple(mapping))

    def pair_plans(self, parity):
        return tuple(self.single_plan(k, parity) for k in self.matched)

    def repair(self, physical):
        return self._repair(physical, self.pair_plans)

    def _repair(self, physical, select_plans):
        incoming = self.named.canonical(physical)
        parity = {v: (incoming & block).bit_count() % 2 for v, block in self.groups.items()}
        plans = select_plans(parity)
        root = {v: v for v in self.groups}
        coordinates = list(range(len(self.native.sites)))
        switches = 0
        for plan in plans:
            u, v = plan.groups
            root[v] = u
            for i, j, flip in plan.mapping:
                coordinates[j] = i
                switches |= flip << j

        active = []
        incident = defaultdict(list)
        contacts = [0, 0, 0]
        matched = {k for plan in plans for k in plan.addresses}
        for k, (u, v) in enumerate(self.named.rosters):
            contacts[int(u not in self.named.free) + int(v not in self.named.free)] += 1
            if k in matched:
                continue
            a, b = root[u], root[v]
            if a == b:
                raise ArithmeticError("an unpriced star shares a root")
            rows = tuple((1 << coordinates[i], s ^ ((switches >> i) & 1),
                          1 << coordinates[j], t ^ ((switches >> j) & 1))
                         for i, s, j, t in self.rows[k])
            active.append(partial(star_mean, rows, (self.groups[a], self.groups[b]), (parity[a], parity[b])))
            incident[a].append(len(active) - 1)
            incident[b].append(len(active) - 1)
        for plan in plans:
            if plan.priced_rows:
                u, _ = plan.groups
                rows = tuple((1 << coordinates[i], a, 1 << coordinates[j], b ^ ((switches >> j) & 1))
                             for i, a, j, b in plan.priced_rows)
                active.append(partial(chosen_bank_mean, rows, self.groups[u], parity[u]))
                incident[u].append(len(active) - 1)

        known = self.named.fiber.pinned
        value = incoming & known
        initial = sum((mean(known, value) for mean in active), Fraction())
        bound = (TWO_FREE * (contacts[0] - len(matched)) + ONE_FREE * contacts[1] + 15 * contacts[2]
                 + sum(plan.price for plan in plans))
        if initial > bound:
            raise ArithmeticError("the actual local means exceed the parity bound")
        for v in sorted(set(root.values()) & self.named.free.keys()):
            sites = tuple(indices(self.groups[v]))
            for site in sites[:-1]:
                bit = 1 << site
                known |= bit
                prices = [sum(active[k](known, value | trial) for k in incident[v])
                          for trial in (0, bit)]
                if prices[1] < prices[0] or (prices[0] == prices[1] and incoming & bit):
                    value |= bit
            bit = 1 << sites[-1]
            known |= bit
            if (value & self.groups[v]).bit_count() % 2 != parity[v]:
                value |= bit
        word = switches ^ sum(((value >> source) & 1) << j for j, source in enumerate(coordinates))
        difference = incoming ^ word
        if difference & self.named.fiber.pinned or any((difference & b).bit_count() % 2 for b in self.groups.values()):
            raise ArithmeticError("the output changed a pin or a requested bundle parity")
        loss, result = self.native.complete(word)
        if loss > initial:
            raise ArithmeticError("the literal completion exceeded its conditional mean")
        return CoupledWord(word, result, loss, initial, bound, tuple(sorted(matched)), tuple(contacts), plans)
