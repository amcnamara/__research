"""Construct and rescore a named word even when its whole-star fiber is imperfect."""

from collections import Counter, defaultdict
from fractions import Fraction

from conditional_implication_moments import solve_gf2
from high_girth_tables_for_balanced_pivot_sources import optimal_word
from interpolating_a_basis_of_the_original_pivot_parities import insert
from one_exterior_parity_per_lifted_pivot import StarChecks
from recovering_signed_five_row_paths import recover_printed_junctions
from signed_cut_or_clique_forest_on_ordinary_triples import _physical_word


def basis_profile(checks, *, consensus=True, changed=()):
    """Interpolate observed signed targets. Return an exterior center and the actual basis."""
    if consensus:
        same_scope = defaultdict(list)
        for p, mask in checks.masks.items():
            same_scope[mask].append(p)
        touched = defaultdict(set)
        for group, rows in checks.model.by_component.items():
            for p, _, _ in rows:
                touched[abs(p)].add(group)
        echelon = {}
        rhs = {}
        for group in sorted(same_scope.values(), key=lambda g: (len(touched[g[0]]) != 1, min(g))):
            p = min(group)
            rank = len(echelon)
            insert(echelon, checks.masks[p], 0)
            if len(echelon) > rank:
                ones = sum(checks.target[i] for i in group)
                rhs[p] = checks.target[p] if 2*ones == len(group) else int(2*ones > len(group))
    else:
        rhs = {p: checks.target[p] for p in checks.basis}
    changed = set(changed)
    if not changed <= rhs.keys():
        raise ValueError("each changed check must be on this received basis")
    packed = solve_gf2((checks.masks[p], bit ^ (p in changed)) for p, bit in rhs.items())
    if packed is None or len(rhs) != len(checks.basis):
        raise ArithmeticError("independent star interpolation failed")
    return {v: (packed >> i) & 1 for i, v in enumerate(checks.names)}, tuple(rhs)


def pivot_mean(parts, flags):
    """Exact expected optimal pivot loss with the remaining component flips fair."""
    count = {0: 1}
    twice_total = 0
    for flag, options in parts.items():
        if flag in flags:
            a, b = options[flags[flag]]
            twice_total += 2 * (a + b)
            count = {imbalance + a - b: n for imbalance, n in count.items()}
        else:
            twice_total += sum(sum(pair) for pair in options)
            following = Counter()
            for a, b in options:
                for imbalance, n in count.items():
                    following[imbalance + a - b] += n
            count = following
    absolute = sum(abs(imbalance)*n for imbalance, n in count.items())
    return Fraction(twice_total, 4) - Fraction(absolute, 2*sum(count.values()))


class BinaryFiber:
    """Keep one binary clause for each row whose exterior literals agree in the fiber."""

    def __init__(self, checks, center):
        if set(center) != set(checks.names) or any(b not in (0, 1) for b in center.values()):
            raise ValueError("supply one bit per exterior name")
        self.checks = checks
        self.center = dict(center)
        owner = {v: group for group, sites in checks.model.sites.items() for v in sites}
        self.clauses = []
        self.parts = {}
        self.neighbors = defaultdict(set)
        for p, a, b in checks.model.rows:
            truth = center[abs(a)] ^ (a < 0)
            if truth != (center[abs(b)] ^ (b < 0)):
                continue
            group = owner[abs(a)]
            # Component keys are negative. Their absolute values are exterior names
            # and are disjoint from every pivot name.
            flag = -group
            self.clauses.append((p, -flag if truth else flag))
            parts = self.parts.setdefault(abs(p), {})
            options = parts.setdefault(flag, [[0, 0], [0, 0]])
            options[truth][int(p < 0)] += 1
            self.neighbors[flag].add(abs(p))

    def from_flags(self, flags):
        """Choose every original pivot optimally after setting the component bits."""
        if any(bit not in (0, 1) for bit in flags.values()) or set(flags) != {
                -group for group in self.checks.model.sites}:
            raise ValueError("supply one flip per exterior component")
        exterior = {v: self.center[v] ^ flags[-group]
                    for group, sites in self.checks.model.sites.items() for v in sites}
        word = optimal_word(self.checks.model.rows, exterior)
        cost = sum(word[abs(p)] == int(p < 0) and flags[abs(f)] == int(f < 0) for p, f in self.clauses)
        return word, cost

    def round_flags(self):
        flags = {}
        initial = sum((pivot_mean(parts, flags) for parts in self.parts.values()), Fraction())
        for flag in sorted(-g for g in self.checks.model.sites):
            costs = []
            for bit in (0, 1):
                flags[flag] = bit
                costs.append(sum(pivot_mean(self.parts[p], flags) for p in self.neighbors[flag]))
            flags[flag] = int(costs[1] < costs[0])
        word, cost = self.from_flags(flags)
        if cost > initial:
            raise ArithmeticError("conditioning increased the initial expected cost")
        return word, cost, initial


def construct(rows, *, consensus=True, changed=(), half=15):
    checks = StarChecks(rows, half)
    center, basis = basis_profile(checks, consensus=consensus, changed=changed)
    fiber = BinaryFiber(checks, center)
    word, cost, initial = fiber.round_flags()
    return word, cost, initial, len(fiber.clauses), basis


def native_word(printed, *, consensus=True):
    printed = tuple(printed)
    rows, decorated, mapping = recover_printed_junctions(printed)
    raw, cost, initial, count, basis = construct(rows, consensus=consensus)
    word = _physical_word(printed, rows, decorated, mapping, raw, cost)
    return word, cost, initial, count, tuple(abs(mapping[p]) for p in basis)
