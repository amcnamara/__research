"""Find a rainbow perfect matching by branching on independent third-shore parities."""

from dataclasses import dataclass
from itertools import combinations, product

from inverting_the_fifteen_copy_fixed_phase_matching_print import recovered_print
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets, projection
from reading_mixed_matching_sat_by_the_total_shore_size import propagated


@dataclass
class MatchingDecision:
    status: str
    selection: set | None
    rank: int
    trials: int
    shores: tuple


def parity_basis(triples, allowed, first, second):
    """Bit zero is the target. Return a basis of actual color classes and consistency."""
    pivots = {}
    colors = []
    consistent = True
    for shore in (first, second, 3-first-second):
        groups = buckets(triples, allowed, shore)
        for name in sorted(groups):
            edges = groups[name]
            row = 1 + sum(1 << (e+1) for e in edges)
            while row > 1:
                leading = row.bit_length()-1
                if leading not in pivots:
                    pivots[leading] = row
                    if shore != first and shore != second:
                        colors.append(tuple(edges))
                    break
                row ^= pivots[leading]
            if row == 1:
                consistent = False
    return colors, consistent


def covered_shores(q, triples):
    if q < 1 or any(len(t) != 3 for t in triples):
        raise ValueError("expected three nonempty shores")
    all_edges = set(range(len(triples)))
    names = set(range(q))
    for side in range(3):
        groups = buckets(triples, all_edges, side)
        if groups.keys() - names or any(len(g) > 3 for g in groups.values()):
            raise ValueError("expected numbered shores and at most three incidences per element")
        if groups.keys() != names:
            return False
    return True


def ranked_matching(q, triples, *, maximum_rank=None):
    """Decide on the admitted rank. A cap exit is reported separately from infeasibility."""
    if not covered_shores(q, triples):
        return MatchingDecision("infeasible", None, 0, 0, ())
    names, all_edges = set(range(q)), set(range(len(triples)))
    if maximum_rank is None:
        maximum_rank = 2*q.bit_length()
    choices = []
    for first, second in combinations(range(3), 2):
        initial, allowed = projection(triples, all_edges, first, second)
        if initial is None:
            return MatchingDecision("infeasible", None, 0, 0, (first, second))
        if {triples[e][3-first-second] for e in allowed} != names:
            return MatchingDecision("infeasible", None, 0, 0, (first, second))
        colors, consistent = parity_basis(triples, allowed, first, second)
        if not consistent:
            return MatchingDecision("infeasible", None, len(colors), 0, (first, second))
        choices.append((len(colors), first, second, colors, allowed))
    rank, first, second, colors, allowed = min(choices, key=lambda c: c[:3])
    pair = (first, second)
    if rank > maximum_rank:
        return MatchingDecision("rank cap", None, rank, 0, pair)
    other = allowed.difference(*colors)
    trials = 0
    for picked in product(*colors):
        trials += 1
        used_left = {triples[e][first] for e in picked}
        used_right = {triples[e][second] for e in picked}
        if len(used_left) != rank or len(used_right) != rank:
            continue
        free = {e for e in other if triples[e][first] not in used_left
                and triples[e][second] not in used_right}
        rest, _ = projection(triples, free, first, second) if free else (set(), set())
        if rest is None or len(rest) != q-rank:
            continue
        selected = rest.union(picked)
        if any({triples[e][s] for e in selected} != names for s in range(3)):
            raise AssertionError("dependent color parities failed to cover all elements")
        return MatchingDecision("perfect", selected, rank, trials, pair)
    return MatchingDecision("infeasible", None, rank, trials, pair)


def compact_matching_word(received, *, solver=ranked_matching):
    model = RainbowSource(received)
    decision = solver(model.q, model.triples)
    if decision.selection is None:
        return decision, None
    word = model.old_word(decision.selection)
    if any(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in received):
        raise AssertionError("matching failed a recovered signed row")
    return decision, word


def select_on_chart(chart, *, solver=ranked_matching, require_perfect=True):
    """Use actual recovered names. Forced sites can be restored after matching."""
    reduced = propagated(chart.scopes, {})
    if reduced is None:
        return MatchingDecision("infeasible", None, 0, 0, ()), None
    fixed, scopes = reduced
    if not scopes:
        return MatchingDecision("perfect", set(), 0, 0, ()), fixed
    shores = [sorted(e for e in scopes if chart.shores[e] == s) for s in range(3)]
    if len({len(shore) for shore in shores}) != 1:
        return MatchingDecision("infeasible", None, 0, 0, ()), None
    names = sorted({v for row in scopes.values() for v in row})
    by_name = {v: [None]*3 for v in names}
    for s, shore in enumerate(shores):
        for n, e in enumerate(shore):
            for v in scopes[e]:
                by_name[v][s] = n
    decision = solver(len(shores[0]), [by_name[v] for v in names])
    if decision.selection is None:
        return decision, None
    fixed.update({v: int(e in decision.selection) for e, v in enumerate(names)})
    if require_perfect and any(sum(fixed[v] for v in row) != 1 for row in chart.scopes.values()):
        raise AssertionError("selected triples disagree with the incoming signed chart")
    return decision, fixed


def fixed_phase_matching_word(received, *, solver=ranked_matching):
    chart = recovered_print(received)
    decision, selected = select_on_chart(chart, solver=solver)
    if selected is None:
        return decision, None
    word, price = chart.extend(selected)
    if price or any(not any(word[abs(x)] == (x > 0) for x in row) for row in received):
        raise AssertionError("matching failed on the numbered fifteen-copy input")
    return decision, word
