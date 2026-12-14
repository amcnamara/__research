"""Witness recovery with separately signed selectors and parity endpoints.

Each active scope in a retained reading must have exactly two forbidden
patterns, agreeing only on the selector. Different selectors can share
arbitrarily many endpoints. An endpoint component can also contain one
selector. The input has no generator, origin, partition, sign calibration
or list of deleted positions.
"""
from horn_deletions_on_the_measured_cubic_span import corner_list
from listing_the_active_triples_on_an_affinely_mixed_binary_map import presentations
from recovering_the_activated_cubic_system_from_one_hidden_map import (
    Span, bits, derived, dot, recover, solver, values,
)


def links(n, rows):
    scopes = {}
    for m, v in rows:
        if m.bit_count() != 3 or not 0 < m < (1 << n) or v & m != v:
            return None
        scopes.setdefault(m, set()).add(v)
    system = {}
    for m, group in scopes.items():
        if len(group) != 2:
            return None
        v, w = group
        pair = v ^ w
        sel = m ^ pair
        if sel.bit_count() != 1:
            return None
        # Each sign maps to affine functions that must vanish.
        f = (pair << 1) | (1 ^ dot(pair, v))
        system.setdefault(sel, ([], []))[int(bool(sel & v))].append(f)
    return system


def alignment(system):
    """One component flip can repair a shared selector at no search cost."""
    selectors = sum(system)
    components = []
    for branches in system.values():
        for branch in branches:
            for f in branch:
                component = f >> 1
                keep = []
                for c in components:
                    if c & component:
                        component |= c
                    else:
                        keep.append(c)
                if (selectors & component).bit_count() > 1:
                    return None
                components = keep+[component]
    return [(c & selectors, c) for c in components if c & selectors]


def unconditional(system):
    # Kernel of the selector coefficient map, keeping constants.
    out = []
    for zero, one in system.values():
        out += derived(zero+[0]*len(one), zero+one)
    return Span(out)


def transversal(system, A, cap):
    """Reach either one sign of each selector, or its private token."""
    if cap < 0:
        raise ValueError("negative allowance")
    initial = Span([1]+A.basis)
    todo = [(initial, [], 0)]
    while todo:
        L, bought, skipped = todo.pop()
        cheap = {}
        for sel, choices in system.items():
            if sel & skipped:
                continue
            for flag, group in enumerate(choices):
                if not any(L.residue(f) for f in group):
                    cheap[sel] = flag
                    break
            else:
                if len(bought)+skipped.bit_count() < cap:
                    todo.append((L, bought, skipped|sel))
                    for group in choices:
                        g = next(f for f in group if L.residue(f))
                        todo.append((Span(L.basis+[g]), bought+[g], skipped))
                break
        else:
            return cheap, bought, skipped
    return None


def trial(n, system, k, trace=None):
    flips = alignment(system)
    if flips is None:
        return "OPEN", None
    A = unconditional(system)
    if not A.residue(1):
        return "NO", None
    cover = transversal(system, A, k)
    if cover is None:
        return "OPEN", None
    cheap, bought, skipped = cover
    if trace is not None:
        trace.update(unconditional=len(A.basis), rank=len(bought),
                     skipped=skipped.bit_count(), selectors=len(system))
    labels = [1]+A.basis+bought
    forms = Span(labels)
    # Insertion order matches the coefficient vector of truth values.
    assert not forms.null
    deferred = list(bits(skipped))
    for signs in range(1 << len(bought)):
        test = 1 | (signs << (1+len(A.basis)))
        fixed = A.basis+[r ^ ((signs >> i) & 1) for i, r in enumerate(bought)]
        for choice in range(1 << len(deferred)):
            gates = sum(1 << deferred[i] for i in bits(choice))
            eqs = list(fixed)
            for sel, branches in system.items():
                if sel & skipped:
                    bit = int(bool(gates & sel))
                else:
                    bit = cheap[sel]
                    if any(dot(forms.solve(f), test) for f in branches[bit]):
                        bit ^= 1
                if bit:
                    gates |= sel
                eqs.extend(branches[bit])
            try:
                sol = solver(n, [f >> 1 for f in eqs]).solve(values(eqs, 1))
            except ValueError:
                continue
            for sel, component in flips:
                if (sol ^ gates) & sel:
                    sol ^= component
            return "YES", sol | gates
    return "NO", None


def decide(n, rows, k, trace=None):
    rows = list(rows)
    system = links(n, rows)
    if system is None:
        return "OPEN", None
    ans, w = trial(n, system, k, trace)
    if ans == "YES":
        assert all(w & m != v for m, v in rows)
    return ans, w


def words(readings, k, log=None):
    for reading in readings:
        trace = {}
        ans, word = decide(reading.chart.n, corner_list(reading), k, trace)
        if log is not None:
            log.append((ans, trace))
        if ans == "YES":
            return ans, reading.lift(word)
        if ans == "NO":
            return ans, None
    return "OPEN", None


def public_word(N, rows, k, log=None):
    return words(presentations(recover(N, rows)), k, log)
