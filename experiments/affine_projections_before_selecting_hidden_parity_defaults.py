"""Keep affine information across roles before choosing any selector sign.

The two public entry points accept the old bit count and maximal corners,
or the ambient bit count and mixed equations. No generators are used.
Every NO uses local impossibility or a split fully decided in both values.
"""
from coupled_parity_selectors_on_an_activated_cubic_list import components, solve
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from opposite_parity_triggers_on_activated_cubic_lists import links
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, derived, multiply, point, recover, values,
)


def parts(system):
    """Connected endpoint components, with isolated selectors added."""
    blocks = components(f for arms in system.values() for arm in arms for f in arm)
    singles = sum(system) & ~sum(blocks)
    return blocks + [1 << j for j in bits(singles)]


def unsplit(n, system):
    rows = [multiply(n, (i << 1) | (1-s), f)
            for i, arms in system.items() for s, arm in enumerate(arms)
            for f in arm]
    return Span(derived(rows, [r >> (n+1) for r in rows]))


def projections(E, blocks):
    """Diagnostic only. Cost of buying every component restriction at once."""
    L = Span(E.basis+[1])
    reps = []
    for a in E.basis:
        for c in blocks:
            f = a & (c << 1)
            if f and L.residue(f):
                reps.append(f)
                L = Span(L.basis+[f])
    return reps


def include(E, new):
    """Return the enlarged system, or None on affine inconsistency."""
    L = Span(E.basis+list(new))
    return L if L.residue(1) else None


def propagate(system, labels, E):
    # Each restart adds an independent affine condition. An arm is cheap
    # if each consequence holds locally. On external edges we may
    # use the current equations but never the selector pin.
    while E is not None:
        pending = {}
        for i, arms in system.items():
            price = []
            choices = []
            for s, arm in enumerate(arms):
                pin = (i << 1) | s
                conditional = include(E, [pin])
                if conditional is None or include(conditional, arm) is None:
                    continue
                choices.append(s)

                def unpaid(f):
                    local = (f >> 1) & labels[i]
                    return (conditional if local else E).residue(f)

                price.append(next((f for f in arm if unpaid(f)), 0))
            if not choices:
                return None, None
            if len(choices) == 1:
                s, = choices
                if price[0] or E.residue((i << 1) | s):
                    E = include(E, [(i << 1) | s]+arms[s])
                    break
            else:
                pending[i] = tuple(price)
        else:
            return E, pending
    return None, None


def obstruction(E, pending, blocks):
    """Return split candidates on failure and a final affine system otherwise."""
    for i, (left, right) in pending.items():
        if left and right:
            return (i << 1, left, right), None
    unique = {i: int(bool(costs[0])) for i, costs in pending.items() if any(costs)}
    defaults = []
    for c in blocks:
        sites = [i for i in unique if c & i]
        if not sites:
            continue
        pins = [(i << 1) | unique[i] for i in sites]
        if include(E, pins) is None:
            assert 2 <= len(sites) <= 3
            # With three conflicting sites there is no pinned selector.
            # One bit covers a dirty component. Retain every failing arm.
            first = sites if len(sites) == 2 else sites[:1]
            return tuple([i << 1 for i in first]+[pending[i][1-unique[i]] for i in sites]), None
        defaults.extend(pins)
    chosen = include(E, defaults)
    assert chosen is not None  # local choices combine into a genuine word
    return (), chosen


def stabilize(system, labels, blocks, E, trace):
    """Probe one conflicting site before spending a level.

    A forced pin and its ordinary consequences go into E for free.
    A surviving pair of opposite signs gives the two affine trials
    needed to charge an indirect split, even on a NO input.
    """
    while True:
        E, prices = propagate(system, labels, E)
        if E is None:
            return None, (), None
        candidates, solution = obstruction(E, prices, blocks)
        if len(candidates) != 4:
            return E, candidates, solution
        bit = candidates[0]
        trace["probes"] += 2
        children = [propagate(system, labels, include(E, [bit | s]))[0]
                    for s in range(2)]
        if all(c is not None for c in children):
            return E, candidates, None
        if all(c is None for c in children):
            return None, (), None
        trace["forced"] += 1
        E = next(c for c in children if c is not None)


def decide(n, rows, k, trace=None, *, cap=None, max_selectors=2):
    """Use k for the promise, cap for separate tests of smaller budgets."""
    if k < 0:
        raise ValueError("negative hidden budget")
    if max_selectors not in (2, 3):
        raise ValueError("expected a two- or three-selector component bound")
    H = list(rows)
    system = links(n, H)
    if system is None:
        return "OPEN", None
    blocks = parts(system)
    if any((c & sum(system)).bit_count() > max_selectors for c in blocks):
        return "OPEN", None
    E = unsplit(n, system)
    if not E.residue(1):
        return "NO", None
    labels = {i: c for c in blocks for i in system if i & c}
    if cap is None:
        cap = max_selectors*k
    if trace is None:
        trace = {}
    trace.update(affine=len(E.basis), nodes=0, depth=0, incompatible=0, two_prices=0)
    if max_selectors == 3:
        trace.update(probes=0, forced=0)
    if cap < 0:
        raise ValueError("negative branch depth")

    def visit(subspace, level):
        trace["nodes"] += 1
        trace["depth"] = max(level, trace["depth"])
        if max_selectors == 3:
            L, candidates, solution = stabilize(system, labels, blocks, subspace, trace)
        else:
            L, prices = propagate(system, labels, subspace)
            if L is not None:
                candidates, solution = obstruction(L, prices, blocks)
        if L is None:
            return "NO", None
        if solution is not None:
            w = solve(n, solution.basis)
            assert w is not None and all(w & m != v for m, v in H)
            return "YES", w
        trace["incompatible" if len(candidates) == 4 else "two_prices"] += 1
        if level == cap:
            return "OPEN", None
        for f in dict.fromkeys(candidates):
            assert L.residue(f) and L.residue(f ^ 1)
            answers = []
            for value in range(2):
                verdict, w = yield (include(L, [f ^ value]), level+1)
                if verdict == "YES":
                    return verdict, w
                answers.append(verdict)
            if answers == ["NO", "NO"]:
                return "NO", None
        return "OPEN", None

    # Pending generators keep depth-first search off the interpreter stack.
    pending = [visit(E, 0)]
    result = None
    while pending:
        try:
            child = pending[-1].send(result)
        except StopIteration as done:
            result = done.value
            pending.pop()
        else:
            pending.append(visit(*child))
            result = None
    return result


def words(readings, k, log=None, *, cap=None, max_selectors=2):
    for reading in readings:
        trace = {}
        ans, word = decide(reading.chart.n, corner_list(reading), k, trace,
                           cap=cap, max_selectors=max_selectors)
        if log is not None:
            log.append((ans, trace))
        if ans == "YES":
            return ans, reading.lift(word)
        if ans == "NO":
            return ans, None
    return "OPEN", None


def public_word(N, rows, k, log=None, *, cap=None, max_selectors=2):
    readings = presentations(recover(N, rows))
    ans, word = words(readings, k, log, cap=cap, max_selectors=max_selectors)
    if word is not None:
        assert not values(rows, point(N, word))
    return ans, word
