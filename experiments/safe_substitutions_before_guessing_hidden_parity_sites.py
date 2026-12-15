"""Public safe substitutions, mandatory selector signs and residual search.

A bit mask i names a selector.  Affine forms use bit zero for the constant.
NO uses only failed exhaustive cases, even on a reading without the promise.
"""
from dataclasses import dataclass

from affine_projections_before_selecting_hidden_parity_defaults import (
    Span, bits, corner_list, include, links, multiply, parts, point, presentations,
    propagate, recover, solve, unsplit, values,
)
from trying_unit_propagation_before_computing_a_hidden_horn_orientation import fails


def unavoidable(n, system):
    """Both signs contribute rank even in the presence of all other terms."""
    rows = []
    group = {}
    for i, arms in system.items():
        for b, arm in enumerate(arms):
            group[i, b] = ((1 << len(arm))-1) << len(rows)
            rows.extend(multiply(n, 2*i+1-b, f) for f in arm)
    kernel = Span(rows).null

    def essential(mask):
        return mask and len(Span(t & mask for t in kernel).basis) < mask.bit_count()

    return sum(i for i in system if all(essential(group[i, b]) for b in (0, 1)))


def boundary(C, H, system, A):
    """Equations on C that kill every incident product at every outside A-trial."""
    clauses = [(m, v) for m, v in H if m & C == m]
    for i, arms in system.items():
        for b, arm in enumerate(arms):
            for f in arm:
                edge = f >> 1
                if i & C:
                    if not edge & C and A.residue(f):
                        clauses.append((i, b*i))
                elif edge & C and A.residue(2*i+1-b):
                    a = edge & -edge
                    clauses.extend((edge, u) for u in (
                        (0, edge) if f & 1 else (a, edge ^ a)))
    return clauses


def greedy(C, rows):
    """Horn unit-refutation test, including the new binary equations."""
    fixed = word = 0
    for j in bits(C):
        fixed |= 1 << j
        if fails(rows, fixed, word):
            word |= 1 << j
            if fails(rows, fixed, word):
                return None
    assert all(word & m != v for m, v in rows)
    return word


@dataclass
class Trial:
    n: int
    H: list
    system: dict
    labels: dict
    affine: object
    basis: list
    report: dict

    def finish(self, cap=None):
        if self.affine is None:
            return "NO", None
        if cap is not None and len(self.basis) > cap:
            return "OPEN", None
        undecided = False
        for signs in range(1 << len(self.basis)):
            self.report["cases"] += 1
            E = include(self.affine, [2*i | ((signs >> j) & 1)
                                      for j, i in enumerate(self.basis)])
            E, _ = propagate(self.system, self.labels, E)
            if E is None:
                continue
            # At a promised reading each propagated trial now extends.
            # Without that guarantee a greedy failure leaves this case open.
            for j in range(self.n):
                if not E.residue(2 << j) or not E.residue((2 << j) | 1):
                    continue
                for value in (0, 1):
                    child = include(E, [(2 << j) | value])
                    L, _ = propagate(self.system, self.labels, child)
                    if L is not None:
                        E = L
                        break
                else:
                    undecided = True
                    break
            else:
                w = solve(self.n, E.basis)
                assert w is not None and all(w & m != v for m, v in self.H)
                return "YES", w
        return ("OPEN" if undecided else "NO"), None


def plan(n, rows, k, report=None):
    """All operations here are polynomial, before charging any guess."""
    if k < 0:
        raise ValueError("negative budget")
    H = list(rows)
    system = links(n, H)
    if system is None:
        return None
    blocks = parts(system)
    names = {1 << j: c for c in blocks for j in bits(c)}
    A = unsplit(n, system)
    report = {} if report is None else report
    report.update(blocks=len(blocks), cases=0, width=max(
        ((c & sum(system)).bit_count() for c in blocks), default=0))
    result = Trial(n, H, system, names, None, [], report)
    if not A.residue(1):
        return result
    pending = []
    pins = []
    for C in blocks:
        w = greedy(C, boundary(C, H, system, A))
        if w is None:
            pending.append(C)
        else:
            pins.extend((2 << j) | ((w >> j) & 1) for j in bits(C))
    report.update(pending=pending, fixed=len(pins))
    if len(pending) > k:
        return None
    E = include(A, pins)
    if E is None:
        return result
    required = unavoidable(n, system)
    report.update(required=required, ranks=[])
    S = Span(E.basis+[1])
    for C in pending:
        marked = required & C
        if marked.bit_count() > 1:
            return None
        sites = marked or (C & sum(system))
        start = len(result.basis)
        for j in bits(sites):
            if S.residue(2 << j):
                result.basis.append(1 << j)
                S = Span(S.basis+[2 << j])
        report["ranks"].append(len(result.basis)-start)
    result.affine = E
    return result


def decide(n, H, k, report=None, *, cap=None):
    x = plan(n, H, k, report)
    return x.finish(cap) if x is not None else ("OPEN", None)


def public_word(N, rows, k, log=None, *, cap=None):
    plans = []
    for reading in presentations(recover(N, rows)):
        x = plan(reading.chart.n, corner_list(reading), k)
        if x is not None:
            plans.append((reading, x))
    for reading, x in sorted(plans, key=lambda p: len(p[1].basis)):
        ans, w = x.finish(cap)
        if log is not None:
            log.append((ans, x.report))
        if ans == "YES":
            physical = reading.lift(w)
            assert not values(rows, point(N, physical))
            return ans, physical
        if ans == "NO":
            return ans, None
    return "OPEN", None
