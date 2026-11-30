"""Find signed two-scope SAT words by serving each binary low clause at a high endpoint."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import product

from charged_quartet_cuts_on_expanding_sat_sources import closest_numbered_word
from implication_pair_selection import solve_binary
from independent_separating_parities_for_two_scope_sat import read_scopes
from matched_components_at_the_clause_cutoff import maximum_matching


@dataclass
class ServiceTable:
    witnesses: dict
    maximal: tuple
    slots: tuple
    fork: bool


def service_table(holes, active, preferred):
    """Build the downward-closed family of signed ports a legal high word can serve."""
    if len(holes) != 3:
        raise ValueError("expected three distinct high holes")
    witnesses = {}
    for corner in range(8):
        if corner in holes:
            continue
        served = active & ~(corner ^ preferred)
        for demand in range(8):
            if demand & ~served == 0:
                witnesses.setdefault(demand, corner)
    maximal = tuple(mask for mask in sorted(witnesses)
                    if not any(mask != other and mask & ~other == 0 for other in witnesses))
    singletons = tuple(1 << j for j in range(3) if active & (1 << j))
    if len(maximal) == 1:
        return ServiceTable(witnesses, maximal, singletons, False)
    if len(maximal) == 3:
        if maximal != (3, 5, 6):
            raise ArithmeticError("unexpected three-way high relation")
        return ServiceTable(witnesses, maximal, (active, active), False)
    first, second = maximal
    common = first & second
    if common:
        # The two noncommon ports are parallel and the common port is independent.
        return ServiceTable(witnesses, maximal, (common, first ^ second), False)
    return ServiceTable(witnesses, maximal, (active,), max(first.bit_count(), second.bit_count()) == 2)


@dataclass
class ServiceFit:
    word: dict
    failed: int
    optimum_proved: bool
    perfect_feasible: bool | None
    forks: int
    three_modes: int


class BinaryLowSource:
    def __init__(self, counts):
        totals, holes, incident = read_scopes(counts)
        if any(len(holes[s]) != total for s, total in totals.items()):
            raise ValueError("expected distinct clauses within every low and high scope")
        self.counts = counts
        self.lows = tuple(sorted(s for s, total in totals.items() if total == 2))
        highs = tuple(sorted(s for s, total in totals.items() if total == 3))
        active = Counter()
        preferred = Counter()
        self.ends = {}
        for low in self.lows:
            first, second = sorted(holes[low])
            spare = first ^ second
            if spare.bit_count() != 1:
                raise ValueError("the two excluded corners must differ at just the spare port")
            ends = []
            for j, site in enumerate(low):
                if spare == 1 << j:
                    continue
                high, = incident[site] - {low}
                port = 1 << high.index(site)
                active[high] |= port
                if not first & (1 << j):
                    preferred[high] |= port
                ends.append((high, port))
            self.ends[low] = tuple(ends)
        self.highs = {h: service_table(holes[h], active[h], preferred[h]) for h in highs}
        self.forks = tuple(h for h, table in self.highs.items() if table.fork)
        self.ternary = tuple(h for h, table in self.highs.items() if len(table.maximal) == 3)

    def fill(self, demands):
        word = {}
        for high, table in self.highs.items():
            corner = table.witnesses[demands.get(high, 0)]
            word.update((site, (corner >> i) & 1) for i, site in enumerate(high))
        return word

    def cost(self, word):
        return sum(count for row, count in self.counts.items()
                   if not any(word[abs(lit)] ^ (lit < 0) for lit in row))

    def match(self, modes):
        """Unfixed forks offer one safe slot. Fixed forks offer all ports of their mode."""
        choices = {low: {} for low in self.lows}
        for low, ends in self.ends.items():
            for high, port in ends:
                options = self.highs[high].slots
                if high in modes:
                    options = tuple(1 << j for j in range(3) if modes[high] & (1 << j))
                for index, allowed in enumerate(options):
                    if port & allowed:
                        choices[low].setdefault((high, index), port)
        matched, _ = maximum_matching(self.lows, choices)
        demands = Counter(modes)
        for low, slot in matched.items():
            demands[slot[0]] |= choices[low][slot]
        return self.fill(demands)

    def two_mode_word(self, prescribed):
        options = {h: (prescribed[h],) if h in prescribed else table.maximal
                   for h, table in self.highs.items()}
        if any(len(m) > 2 for m in options.values()):
            raise ValueError("pin one maximal mask at every remaining three-mode high")
        indices = {h: i for i, h in enumerate(options, 1)}
        checks = []
        for ends in self.ends.values():
            literals = []
            for high, port in ends:
                allowed = options[high]
                if all(mask & port for mask in allowed):
                    break
                if allowed[0] & port:
                    literals.append(-indices[high])
                elif allowed[-1] & port:
                    literals.append(indices[high])
            else:
                if not literals:
                    return None
                checks.append((literals[0], literals[-1]))
        positive = solve_binary(len(indices), checks)
        if positive is None:
            return None
        modes = {h: m[-1] if indices[h] in positive else m[0] for h, m in options.items()}
        return self.fill(modes)

    def fit(self, trial_budget=None):
        # Default schedules at most linearly many matches and binary solves per old input.
        if trial_budget is None:
            trial_budget = len(self.lows) + 1
        if type(trial_budget) is not int or trial_budget < 1:
            raise ValueError("expected a positive trial budget")
        best = self.match({})
        cost = self.cost(best)
        if 2 * cost > len(self.forks):
            raise ArithmeticError("safe-slot fitting exceeded the half-fork bound")
        exact = not self.forks or not cost
        doable = (1 << len(self.forks)) <= trial_budget
        if cost and doable:
            for selected in product(*(self.highs[h].maximal for h in self.forks)):
                word = self.match(dict(zip(self.forks, selected, strict=True)))
                loss = self.cost(word)
                if loss < cost:
                    best, cost = word, loss
                if not cost:
                    break
            exact = True
        feasible = (cost == 0) if exact else None
        if not exact and 3**len(self.ternary) <= trial_budget:
            feasible = False
            for selected in product(*(self.highs[h].maximal for h in self.ternary)):
                word = self.two_mode_word(dict(zip(self.ternary, selected, strict=True)))
                if word is not None:
                    if self.cost(word):
                        raise ArithmeticError("binary modes failed their signed clauses")
                    best, cost, exact, feasible = word, 0, True, True
                    break
        return ServiceFit(best, cost, exact, feasible, len(self.forks), len(self.ternary))


def binary_low_old_word(rows):
    return BinaryLowSource(Counter(tuple(row) for row in rows)).fit().word


def binary_low_numbered_word(printed):
    """Recover the folded clauses and return a verified complete private word."""
    return closest_numbered_word(printed, binary_low_old_word)
