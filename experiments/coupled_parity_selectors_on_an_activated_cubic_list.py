"""Couple two shared selector sites per endpoint component.

A gate is one-hot. The two lists at a gate contain affine endpoint
equations, with the constant in bit zero. Defaults are chosen in pairs.
Nondefault choices propagate along paths, even through many components.
"""
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from opposite_parity_triggers_on_activated_cubic_lists import links, unconditional
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, dot, multiply, recover, solver, values,
)


def lift_loss(n, system):
    mixed, split = [], []
    for sel, arms in system.items():
        for flag, arm in enumerate(arms):
            for f in arm:
                mixed.append(multiply(n, (sel << 1) | (1-flag), f))
                split.append(multiply(2*n, (sel << (n+1)) | (1-flag), f))
    return len(Span(split).basis)-len(Span(mixed).basis)


def components(equations):
    parts = []
    for f in equations:
        c = f >> 1
        if c:
            other = []
            for prev in parts:
                if prev & c:
                    c |= prev
                else:
                    other.append(prev)
            parts = other+[c]
    return parts


def solve(n, eqs):
    try:
        return solver(n, [f >> 1 for f in eqs]).solve(values(eqs, 1))
    except ValueError:
        return None


def groups(n, original, A):
    # An impossible arm contributes a single inconsistent equation.
    # Its discarded edges must not tie two independent potential choices.
    system = {i: tuple(arm if (Span(A.basis+arm).residue(1)) else [1]
                       for arm in arms) for i, arms in original.items()}
    if any(arms == ([1], [1]) for arms in system.values()):
        return "NO"
    edges = [f for arms in system.values() for arm in arms for f in arm]
    remaining = sum(system)
    blocks = []
    for c in components(edges):
        sites = c & remaining
        remaining ^= sites
        if not sites:
            continue
        if sites.bit_count() > 2:
            return "OPEN"
        default = 0
        if sites.bit_count() == 2:
            default = solve(n, [f for arms in system.values() for arm in arms
                                for f in arm if (f >> 1) & c])
        blocks.append((c, sites, None if default is None else default & sites))
    blocks += [(0, 1 << i, 0) for i in bits(remaining)]
    return system, blocks


def cover(system, A, blocks, budget):
    # Cost = bought forms + number of exceptional groups.
    todo = [(Span([1]+A.basis), [], 0, 0)]
    while todo:
        L, bought, skipped, price = todo.pop()
        defaults = 0
        for _, sites, potential in blocks:
            if skipped & sites:
                continue
            missing = []
            if potential is not None:
                for pattern in (potential, sites ^ potential):
                    f = next((f for j in bits(sites)
                              for f in system[1 << j][(pattern >> j) & 1]
                              if L.residue(f)), None)
                    if f is None:
                        defaults |= pattern
                        break
                    missing.append(f)
            if potential is None or len(missing) == 2:
                if price < budget:
                    todo.append((L, bought, skipped | sites, price+1))
                    for f in set(missing):
                        todo.append((Span(L.basis+[f]), bought+[f], skipped, price+1))
                break
        else:
            return defaults, bought, skipped, price
    return None


def propagate(n, system, defaults, fixed, flags, equations,
              forced, trace=None):
    # Cheap equations hold on the entire branch whenever not forced.
    while True:
        gates = (defaults ^ forced) & ~fixed | flags
        eqs = equations+[f for i, arms in system.items()
                         for f in arms[int(bool(i & gates))]]
        sol = solve(n, eqs)
        if sol is None:
            return None
        parts = components(eqs)
        flips = 0
        growth = 0
        for c in parts:
            shared = c & sum(system)
            mismatch = (sol ^ gates) & shared
            if mismatch == shared:
                flips |= c
            elif mismatch:
                if shared & fixed:
                    return None
                assert shared.bit_count() == 2 and (forced & shared).bit_count() == 1
                growth |= shared
        if not growth:
            return ((sol ^ flips) & ~sum(system)) | gates
        if trace is not None:
            trace["steps"] += 1
        forced |= growth


def decide(n, H, budget, trace=None):
    if budget < 0:
        raise ValueError("negative budget")
    H = list(H)
    original = links(n, H)
    if original is None:
        return "OPEN", None
    A = unconditional(original)
    if not A.residue(1):
        return "NO", None
    data = groups(n, original, A)
    if isinstance(data, str):
        return data, None
    system, blocks = data
    found = cover(system, A, blocks, budget)
    if found is None:
        return "OPEN", None
    defaults, bought, fixed, price = found
    # In any component touched by a representative, fix the shared
    # values now. All remaining paired components have a potential.
    for c, sites, _ in blocks:
        if any((f >> 1) & c for f in bought):
            fixed |= sites
    deferred = list(bits(fixed))
    forms = Span([1]+A.basis+bought)
    assert not forms.null
    if trace is not None:
        trace.update(price=price, rank=len(bought), fixed=len(deferred),
                     pairs=sum(s.bit_count() == 2 for c, s, z in blocks),
                     steps=0)
    for assignment in range(1 << len(bought)):
        test = 1 | (assignment << (1+len(A.basis)))
        # All active arms together already imply A. No large-support
        # row of A should be treated as a graph edge.
        equations = [f ^ ((assignment >> j) & 1) for j, f in enumerate(bought)]
        forced = sum(i for i, arms in system.items() if not (i & fixed)
                     and any(dot(forms.solve(f), test) for f in arms[int(bool(i & defaults))]))
        for choice in range(1 << len(deferred)):
            flags = sum(1 << deferred[i] for i in bits(choice))
            word = propagate(n, system, defaults, fixed, flags, equations,
                             forced, trace)
            if word is not None:
                assert all(word & m != v for m, v in H)
                return "YES", word
    return "NO", None


def words(readings, budget, log=None):
    for reading in readings:
        trace = {}
        ans, word = decide(reading.chart.n, corner_list(reading), budget, trace)
        if log is not None:
            log.append((ans, trace))
        if ans == "YES":
            return ans, reading.lift(word)
        if ans == "NO":
            return ans, None
    return "OPEN", None


def public_word(N, rows, budget, log=None):
    return words(presentations(recover(N, rows)), budget, log)
