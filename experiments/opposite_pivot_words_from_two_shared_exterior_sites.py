"""Complete complementary words when each received roster can reverse its pivot polarity."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import ceil

from implication_pair_selection import solve_binary
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from replaying_cut_orientations_on_the_numbered_folded_quotient import lift_literal_word


def binary_word(sites, clauses, pins=()):
    """Solve on the actual site names even if the native numbering is sparse."""
    names = sorted(sites)
    rank = {v: i for i, v in enumerate(names, 1)}

    def encode(lit):
        return rank[abs(lit)] if lit > 0 else -rank[-lit]

    pairs = [(encode(a), encode(b)) for a, b in clauses]
    answer = solve_binary(len(names), pairs, pins=[encode(v) for v in pins])
    if answer is None:
        return None
    return {v: int(i in answer) for v, i in rank.items()}


@dataclass
class Roster:
    sites: tuple
    pivots: list
    pairs: set


def published_rosters(source):
    groups = {}
    for i, star in enumerate(source.stars):
        rows = source.rows[30*i:30*i+30]
        sites = tuple(sorted(abs(v) for row in rows for v in row[1:]))
        if sites not in groups:
            groups[sites] = Roster(sites, [], set())
        group = groups[sites]
        group.pivots.append(star.pivot)
        for pivot, a, b in rows:
            pair = (a, b) if pivot > 0 else (-a, -b)
            group.pairs.add(tuple(sorted(pair)))
    return tuple(groups[key] for key in sorted(groups))


@dataclass(frozen=True)
class SharedPrice:
    pivots: int
    total_bias: int
    total_cross: int
    floor: int


def shared_pivot_floors(source):
    """Use first and second moments from every literal row to bound all possible exteriors."""
    by_pairs = defaultdict(list)
    for i in range(len(source.stars)):
        table = {}
        for p, a, b in source.rows[30*i:30*i+30]:
            pair = tuple(sorted((abs(a), abs(b))))
            sign = 1 if (a < 0) == (b < 0) else -1
            table[pair] = sign, sign if p > 0 else -sign
        key = tuple(sorted(table))
        by_pairs[key].append(tuple(table[e] for e in key))
    result = []
    for patterns in by_pairs.values():
        columns = tuple(zip(*patterns))
        bias = sum(abs(sum(s for s, _ in col)) for col in columns)
        cross = sum(abs(sum(u*v for (_, u), (_, v) in zip(left, right)))
                    for left, right in combinations(columns, 2))
        size = len(patterns)
        bound = Fraction(123*size - 5*bias - cross, 20)
        result.append(SharedPrice(size, bias, cross, max(0, ceil(bound))))
    return tuple(result)


def complete_opposite_pair(printed, source, decorated, raw):
    """Keep the selected pivot bits fixed while generating and scoring both private words."""
    mapping = {abs(v): abs(v) for row in printed for v in row}
    words, costs = [], []
    for phase in (0, 1):
        bits = {v: bit ^ phase for v, bit in raw.items()}
        paid = sum(all(bits[abs(v)] == (v < 0) for v in row) for row in source.rows)
        word, cost = lift_literal_word(printed, source.rows, decorated, mapping, bits, paid)
        words.append(word)
        costs.append(cost)
    return tuple(words), tuple(costs)


@dataclass
class OppositePair:
    words: tuple
    costs: tuple
    perfect_status: str
    boundary_sizes: tuple
    local_calls: int
    majority_costs: tuple
    edit_bound: int


def opposite_roster_pair(printed):
    """Decide perfect grouped pairs at two contacts, and price majority gluing at any width."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    groups = published_rosters(source)
    occurrence = Counter(v for group in groups for v in group.sites)
    boundary = [tuple(v for v in group.sites if occurrence[v] > 1) for group in groups]
    sizes = tuple(map(len, boundary))
    calls = 0
    votes = defaultdict(Counter)
    for group in groups:
        word = binary_word(group.sites, sorted(group.pairs))
        calls += 1
        if word is None:
            return OppositePair((), (), "infeasible roster", sizes, calls, (), 0)
        for v, bit in word.items():
            votes[v][bit] += len(group.pivots)
    raw = {v: int(w[1] > w[0]) for v, w in votes.items()}
    raw.update((star.pivot, 0) for star in source.stars)
    edit_bound = sum(min(w[0], w[1]) for w in votes.values())
    words, costs = complete_opposite_pair(printed, source, decorated, raw)
    if sum(costs) > edit_bound:
        raise ArithmeticError("native pair exceeded its count of edited site incidences")
    best = OppositePair(words, costs, "unresolved above two shared sites", sizes, calls, costs, edit_bound)
    if max(costs) == 0:
        best.perfect_status = "perfect"
        return best
    if max(sizes) > 2:
        return best

    retained = []
    global_clauses = []
    for group, ports in zip(groups, boundary):
        allowed = {}
        for values in product((0, 1), repeat=len(ports)):
            if values in allowed:
                continue
            pins = [v if bit else -v for v, bit in zip(ports, values)]
            model = binary_word(group.sites, sorted(group.pairs), pins)
            calls += 1
            if model is not None:
                allowed[values] = (0, model)
                reverse = tuple(1-b for b in values)
                allowed.setdefault(reverse, (1, model))
        for values in product((0, 1), repeat=len(ports)):
            if values not in allowed:
                # Nonempty single-port groups admit both choices by global reversal.
                if len(ports) != 2:
                    raise ArithmeticError("locally satisfiable roster lost its symmetric unary projection")
                global_clauses.append(tuple(-v if b else v for v, b in zip(ports, values)))
        retained.append(allowed)
    shared = {v for v, degree in occurrence.items() if degree > 1}
    outside = binary_word(shared, global_clauses)
    best.local_calls = calls
    if outside is None:
        best.perfect_status = "inconsistent two-site constraints"
        return best
    raw = {}
    for group, ports, allowed in zip(groups, boundary, retained):
        values = tuple(outside[v] for v in ports)
        phase, model = allowed[values]
        for v, bit in model.items():
            chosen = bit ^ phase
            if v in raw and raw[v] != chosen:
                raise ArithmeticError("two locally selected words disagree on a named boundary site")
            raw[v] = chosen
        raw.update((p, phase) for p in group.pivots)
    best.words, best.costs = complete_opposite_pair(printed, source, decorated, raw)
    if best.costs != (0, 0):
        raise ArithmeticError("a feasible binary backtrace failed on the original clauses")
    best.perfect_status = "perfect"
    return best
