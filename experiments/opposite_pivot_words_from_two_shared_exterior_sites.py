"""Complete complementary words when each received roster can reverse its pivot polarity."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import ceil

import networkx as nx

from implication_pair_selection import solve_binary
from numbering_and_sibling_pairs_on_both_native_sat_printers import full_block_quotients, record_from_native
from ordered_connected_words_from_weighted_signed_cuts import block_lengths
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


def nondominated(entries):
    frontier = {}
    least = None
    for key in sorted(entries):
        if least is None or key[1] < least:
            frontier[key] = entries[key]
            least = key[1]
    return frontier


@dataclass
class ComponentPair:
    words: tuple
    costs: tuple
    sizes: tuple
    widths: tuple
    block_length: int | None
    pivot_template: str


def component_costs(source, coordinates, pivots, cap):
    """Compute both original costs in one transported chart for a given first pivot word."""
    graph = nx.Graph()
    rows = Counter()
    for p, u, v in source.rows:
        a, left_phase = coordinates[abs(u)]
        b, right_phase = coordinates[abs(v)]
        bank = int(p < 0) ^ pivots[abs(p)]
        a = -a if left_phase ^ (u < 0) ^ bank else a
        b = -b if right_phase ^ (v < 0) ^ bank else b
        graph.add_edge(abs(a), abs(b))
        rows[(bank, *sorted((a,b)))] += 1
    components = [tuple(sorted(c)) for c in nx.connected_components(graph)]
    owner = {v: j for j, c in enumerate(components) for v in c}
    tables = [Counter() for c in components]
    for key, weight in rows.items():
        tables[owner[abs(key[1])]][key] = weight
    levels = [{(0,0): None}]
    for sites, table in zip(components, tables):
        clauses = [(a,b) for _,a,b in table]
        zero = binary_word(sites, clauses)
        if zero is not None:
            options = {(0,0): sum(zero[v] << i for i,v in enumerate(sites))}
        elif len(sites) > cap:
            return None
        else:
            by_site = {v: i for i, v in enumerate(sites)}
            terms = [(bank, 1 << by_site[abs(a)], int(a < 0), 1 << by_site[abs(b)], int(b < 0), w)
                     for (bank, a, b), w in table.items()]
            options = {}
            for mask in range(1 << len(sites)):
                loss = [0,0]
                for bank, i, s, j, t, weight in terms:
                    if bool(mask & i) == s and bool(mask & j) == t:
                        loss[bank] += weight
                options.setdefault(tuple(loss), mask)
            options = nondominated(options)
        combined = {}
        for p in levels[-1]:
            for q, mask in options.items():
                key = p[0]+q[0], p[1]+q[1]
                combined.setdefault(key, (p, mask))
        levels.append(nondominated(combined))
    best = min(levels[-1], key=lambda p: (max(p), sum(p), p))
    key = best
    typed = {}
    for sites, level in reversed(list(zip(components, levels[1:]))):
        key, mask = level[key]
        typed.update((v, (mask >> i) & 1) for i, v in enumerate(sites))
    raw = dict(pivots)
    raw.update((v, typed[t] ^ phase) for v, (t, phase) in coordinates.items())
    return raw, best, tuple(map(len, components)), tuple(map(len, levels))


def opposite_component_pair(printed, *, include_quotients=True):
    """Try physical and recovered component tables, comparing the actual larger loss first."""
    printed = tuple(printed)
    source, decorated = record_from_native(printed)
    cap = max(2, len(source.stars).bit_length()-1)
    sites = {abs(v) for row in source.rows for v in row[1:]}
    constant = {star.pivot: 0 for star in source.stars}

    def candidate(coordinates, pivots, length, template):
        result = component_costs(source, coordinates, pivots, cap)
        if result is None:
            return None
        raw, expected, sizes, widths = result
        words, costs = complete_opposite_pair(printed, source, decorated, raw)
        if costs != expected:
            raise ArithmeticError("Pareto backtrace disagrees with the two native costs")
        return ComponentPair(words, costs, sizes, widths, length, template)

    best = candidate({v: (v,0) for v in sites}, constant, None, "physical constant")
    solved_physical = best is not None
    if not include_quotients or (best is not None and max(best.costs) == 0):
        return best
    for length, quotient in full_block_quotients(source, block_lengths(len(source.stars))):
        coords = {v: quotient.coordinates[v] for v in sites}
        programs = [] if solved_physical else [(constant, "physical constant")]
        phases = {p: quotient.coordinates[p][1] for p in constant}
        if len(set(phases.values())) > 1:
            programs.append((phases, "quotient constant"))
        for pivots, template in programs:
            trial = candidate(coords, pivots, length, template)
            if trial is not None and (best is None or
                    (max(trial.costs), sum(trial.costs)) < (max(best.costs), sum(best.costs))):
                best = trial
                if max(best.costs) == 0:
                    return best
    return best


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
