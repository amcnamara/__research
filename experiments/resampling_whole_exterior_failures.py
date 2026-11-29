"""Resample an actual unfillable exterior component and return a named SAT word."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod

from choosing_pivot_polarities_before_exterior_pairs import named_two_sat
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word
from small_components_of_the_balanced_exterior import ExteriorComponents


class EnumeratedFailure:
    def __init__(self, sites, pairs):
        self.values = bytes(named_two_sat(sites, [pair for i, pair in enumerate(pairs) if mask >> i & 1])
                            is None for mask in range(1 << len(pairs)))

    def probability(self, active):
        values = self.values
        for q in active:
            if q == 0 or q == 1:
                values = values[int(q)::2]
            else:
                a, b = q.numerator, q.denominator
                values = [(b-a)*u + a*v for u, v in zip(values[::2], values[1::2])]
        return Fraction(values[0], prod(q.denominator for q in active))


@cache
def relation_maps(size, positions):
    """Lift a relation on positions to the bag, or project a bag relation onto them."""
    restrictions = [sum(((word >> p) & 1) << j for j, p in enumerate(positions))
                    for word in range(1 << size)]
    lifts = tuple(sum(1 << word for word, sub in enumerate(restrictions) if mask >> sub & 1)
                  for mask in range(1 << (1 << len(positions))))
    projections = [0]
    for mask in range(1, 1 << (1 << size)):
        first = mask & -mask
        projections.append(projections[mask ^ first] | (1 << restrictions[first.bit_length()-1]))
    return lifts, tuple(projections)


class EliminatedFailure:
    """Distribution of the entire feasible relation on each remaining separator."""
    def __init__(self, sites, pairs, width, order=None):
        neighbors = {v: set() for v in sites}
        pending = defaultdict(set)
        scopes = []
        self.active_relations = []
        self.steps = []
        for i, pair in enumerate(pairs):
            a, b = sorted(pair, key=abs)
            u, v = abs(a), abs(b)
            neighbors[u].add(v)
            neighbors[v].add(u)
            pending[u].add(i)
            pending[v].add(i)
            scopes.append((u, v))
            false = int(a < 0) + 2*int(b < 0)
            self.active_relations.append(15 ^ (1 << false))
        order = None if order is None else tuple(order)
        if order is not None and (len(order) != len(sites) or set(order) != set(sites)):
            raise ValueError("the supplied elimination order must contain every exterior site once")
        for j in range(len(sites)):
            v = min(neighbors, key=lambda u: (len(neighbors[u]), u)) if order is None else order[j]
            adjacent = sorted(neighbors.pop(v))
            if len(adjacent) > width:
                raise ValueError("exterior elimination exceeds the specified width")
            bag = tuple(sorted([v, *adjacent]))
            children = sorted(pending.pop(v))
            lifts = []
            for i in children:
                positions = tuple(bag.index(u) for u in scopes[i])
                lifts.append(relation_maps(len(bag), positions)[0])
            positions = tuple(bag.index(u) for u in adjacent)
            self.steps.append((tuple(zip(children, lifts)), relation_maps(len(bag), positions)[1]))
            for u in adjacent:
                pending[u].difference_update(children)
                pending[u].add(len(scopes))
                neighbors[u].remove(v)
            for a, b in combinations(adjacent, 2):
                neighbors[a].add(b)
                neighbors[b].add(a)
            scopes.append(tuple(adjacent))
        if not self.steps or any(not scopes[len(pairs)+i] for i in range(len(self.steps)-1)):
            raise ValueError("the elimination law takes one connected exterior component")

    def probability(self, active):
        laws = []
        for signed, q in zip(self.active_relations, active, strict=True):
            law = {}
            if q != 1:
                law[15] = q.denominator - q.numerator
            if q:
                law[signed] = q.numerator
            laws.append(law)
        for children, projection in self.steps:
            # The all-ones relation is the neutral element for intersection.
            joint = {len(projection)-1: 1}
            for child, lift in children:
                merged = Counter()
                for left, u in joint.items():
                    for right, v in laws[child].items():
                        merged[left & lift[right]] += u*v
                joint = merged
            projected = Counter()
            for mask, weight in joint.items():
                projected[projection[mask]] += weight
            laws.append(projected)
        return Fraction(laws[-1].get(0, 0), prod(q.denominator for q in active))


def coin(probability, rng):
    if probability == 0 or probability == 1:
        return int(probability)
    return int(rng.randrange(probability.denominator) < probability.numerator)


class ComponentEvent:
    def __init__(self, rows, sites, prior, table_limit, width, order=None):
        self.literals = tuple(p for p, _, _ in rows)
        self.pairs = tuple((a, b) for _, a, b in rows)
        self.sites = sites
        self.q = tuple(prior[abs(p)] if p < 0 else 1-prior[p] for p in self.literals)
        self.law = (EnumeratedFailure(sites, self.pairs) if len(rows) <= table_limit
                    else EliminatedFailure(sites, self.pairs, width, order))
        self.mass = self.law.probability(self.q)
        self.essential = []
        pins = list(self.q)
        for i, q in enumerate(self.q):
            pins[i] = Fraction(1)
            if self.law.probability(pins) > self.mass:
                self.essential.append(i)
            pins[i] = q

    def failed(self, word):
        pairs = [pair for p, pair in zip(self.literals, self.pairs) if word[abs(p)] == (p < 0)]
        return named_two_sat(self.sites, pairs) is None

    def retention_coins(self, active):
        """Probabilities of retaining each original one, conditioned on its original prefix."""
        pins = list(self.q)
        mass = self.mass
        for i in self.essential:
            pins[i] = Fraction(active[i])
            next_mass = self.law.probability(pins)
            if not next_mass:
                raise ValueError("the supplied activation pattern does not fail")
            if active[i]:
                yield i, mass/next_mass
            mass = next_mass
        if mass != 1:
            raise ValueError("the supplied activation pattern does not fail")

    def resample(self, word, rng):
        active = tuple(int(word[abs(p)] == (p < 0)) for p in self.literals)
        for i, retain in self.retention_coins(active):
            if not coin(retain, rng):
                p = self.literals[i]
                word[abs(p)] = int(p > 0)


@dataclass
class WordDraw:
    word: dict | None
    calls: int
    phases: int


class WholeEventSystem:
    def __init__(self, rows, prior=None, *, half=15, table_limit=12, width=2, orders=None):
        self.model = ExteriorComponents(rows, half)
        orders = {} if orders is None else orders
        if not set(orders) <= self.model.sites.keys():
            raise ValueError("elimination orders must refer to observed exterior components")
        if prior is None:
            self.prior = dict.fromkeys(self.model.pivots, Fraction(1, 2))
        else:
            self.prior = {p: Fraction(q) for p, q in prior.items()}
        if set(self.prior) != self.model.pivots or any(not 0 < q < 1 for q in self.prior.values()):
            raise ValueError("each observed pivot needs a full-support probability of bit one")
        self.events = {}
        owners = defaultdict(set)
        for c, sites in self.model.sites.items():
            local = self.model.by_component[c]
            if len({abs(p) for p, _, _ in local}) != len(local):
                raise ValueError("each pivot must have one row per exterior component")
            if len(local) == 1 or named_two_sat(sites, [(a, b) for _, a, b in local]) is not None:
                continue
            event = ComponentEvent(local, sites, self.prior, table_limit, width, orders.get(c))
            self.events[c] = event
            for i in event.essential:
                owners[event.literals[i]].add(c)
        self.neighbors = {c: set() for c in self.events}
        for p in self.model.pivots:
            for c in owners[p]:
                self.neighbors[c].update(owners[-p])
            for c in owners[-p]:
                self.neighbors[c].update(owners[p])

    def draw(self, rng, call_limit):
        if call_limit < 0:
            raise ValueError("the oracle call limit must be nonnegative")
        word = {p: coin(self.prior[p], rng) for p in sorted(self.prior)}
        calls = phases = 0
        order = sorted(self.events)
        while True:
            blocked = set()
            for c in order:
                if c in blocked or not self.events[c].failed(word):
                    continue
                if calls == call_limit:
                    return WordDraw(None, calls, phases)
                self.events[c].resample(word, rng)
                calls += 1
                blocked.add(c)
                blocked.update(self.neighbors[c])
            if not blocked:
                break
            phases += 1
        for c, sites in self.model.sites.items():
            local = self.model.by_component[c]
            if len(local) == 1:
                _, a, b = local[0]
                word.update({abs(a): int(a > 0), abs(b): int(b > 0)})
            else:
                active = [(a, b) for p, a, b in local if word[abs(p)] == (p < 0)]
                exterior = named_two_sat(sites, active)
                if exterior is None:
                    raise ArithmeticError("a remaining whole component failed its literal completion")
                word.update(exterior)
        if any(all(word[abs(v)] == (v < 0) for v in row) for row in self.model.rows):
            raise ArithmeticError("the returned word fails a received ordinary clause")
        return WordDraw(word, calls, phases)


def native_whole_word(printed, rng, call_limit, prior=None, **options):
    printed = tuple(tuple(row) for row in printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    result = WholeEventSystem(rows, prior, **options).draw(rng, call_limit)
    if result.word is not None:
        result.word = _physical_word(printed, rows, decorated, mapping, result.word, 0)
    return result
