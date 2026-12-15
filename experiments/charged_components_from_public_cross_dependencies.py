"""Directly acquire a bounded list of parity splits from the measured links.

The span, orientation and deletion set used in the cost proof are unknown.
The code needs neither probe trials nor an enumeration of the selector signs.
"""
from collections import defaultdict

from affine_projections_before_selecting_hidden_parity_defaults import (
    Span, bits, corner_list, include, links, parts, point, presentations,
    propagate, recover, solve, unsplit, values,
)


def crossings(system, labels):
    """Precompute a basis of quadratic dependencies on each unordered pair.

    A product contributes the two pairs joining the selector to its endpoints.
    Ignore the affine tail here, including the sign of the selector.
    """
    pairs = defaultdict(list)
    for i, arms in system.items():
        for arm in arms:
            for f in arm:
                j = (f >> 1) & -(f >> 1)
                a, b = labels[i], labels[j]
                if a != b:
                    pairs[min(a, b), max(a, b)].append((i, f))
    out = defaultdict(list)
    for (a, b), rows in pairs.items():
        cols = {}
        def quad(i, f):
            return sum(1 << cols.setdefault(i | (1 << j), len(cols)) for j in bits(f >> 1))
        for v in Span(quad(*r) for r in rows).null:
            sums = defaultdict(int)
            for j in bits(v):
                i, f = rows[j]
                sums[i] ^= f
            for c, d in ((a, b), (b, a)):
                out[c].append((d, tuple((i, f) for i, f in sums.items() if i & c and f)))
    return out


def default_word(system, E, prices):
    """Just a point for evaluating affine forms. It need not satisfy E."""
    word = 0
    for i in system:
        if i in prices:
            left, right = prices[i]
            assert not (left and right)
            if left:
                word |= i
        elif not E.residue((i << 1) | 1):
            word |= i
        else:
            assert not E.residue(i << 1)
    return word


def projected_rows(C, cross, prices, default):
    for D, sums in cross.get(C, ()):
        row = 0
        for i, f in sums:
            if i in prices and (f & (2*default+1)).bit_count() & 1:
                row |= i
        if row:
            yield D, row


def locate(C, cross, prices, default):
    """Retain the source component of each independent ORIGINAL row."""
    seen = {}
    result = []
    for D, mask in projected_rows(C, cross, prices, default):
        r = mask
        while r:
            pivot = r.bit_length()
            if pivot not in seen:
                seen[pivot] = r
                result.append((D, mask))
                break
            r ^= seen[pivot]
    return result


def propose(system, blocks, cross, E, prices):
    for i, (left, right) in prices.items():
        if left and right:
            return (i << 1, left, right), None, None
    guess = default_word(system, E, prices)
    fixed = []
    for c in blocks:
        test = [2*i | int(bool(i & guess)) for i, p in prices.items() if i & c and any(p)]
        if not test:
            continue
        if include(E, test):
            fixed.extend(test)
            continue
        selected = locate(c, cross, prices, guess)
        candidates = []
        for d in dict.fromkeys([d for d, _ in selected]+[c]):
            sites = [i for i in prices if i & d]
            assert sites
            candidates.append(2*sites[0])
            for i in sites:
                left, right = prices[i]
                if left or right:
                    candidates.append(left or right)
        return tuple(dict.fromkeys(candidates)), None, (c, selected)
    answer = include(E, fixed)
    assert answer is not None
    return (), answer, None


def width(system, blocks):
    selectors = sum(system)
    return max(((c & selectors).bit_count() for c in blocks), default=0)


def decide(n, rows, k, trace=None, *, cap=None):
    if k < 0 or (cap is not None and cap < 0):
        raise ValueError("negative parameter")
    H = list(rows)
    system = links(n, H)
    if system is None:
        return "OPEN", None
    blocks = parts(system)
    s = width(system, blocks)
    depth = s*k if cap is None else cap
    A = unsplit(n, system)
    labels = {1<<j: c for c in blocks for j in bits(c)}
    cross = crossings(system, labels)
    if trace is None:
        trace = {}
    trace.update(width=s, affine=len(A.basis), nodes=0, depth=0,
                 pairs=0, external=0, priced=0, first=None)
    if not A.residue(1):
        return "NO", None

    def visit(L, level):
        trace["nodes"] += 1
        trace["depth"] = max(trace["depth"], level)
        E, prices = propagate(system, labels, L)
        if E is None:
            return "NO", None
        choices, answer, evidence = propose(system, blocks, cross, E, prices)
        if answer is not None:
            w = solve(n, answer.basis)
            assert w is not None and all(w & m != v for m, v in H)
            return "YES", w
        assert 0 < len(choices) <= (s+1)**2
        if evidence is None:
            trace["priced"] += 1
        else:
            trace["pairs"] += 1
            trace["external"] += bool(evidence[1])
        if trace["first"] is None:
            trace["first"] = evidence, choices
        if level == depth:
            return "OPEN", None
        for f in choices:
            assert E.residue(f) and E.residue(f ^ 1)
            negative = True
            for value in range(2):
                result = yield (include(E, [f ^ value]), level+1)
                if result[0] == "YES":
                    return result
                negative &= result[0] == "NO"
            if negative:
                return "NO", None
        return "OPEN", None

    stack = [visit(A, 0)]
    answer = None
    while stack:
        try:
            request = stack[-1].send(answer)
        except StopIteration as end:
            answer = end.value
            stack.pop()
        else:
            stack.append(visit(*request))
            answer = None
    return answer


def public_word(N, rows, k, log=None):
    """Try narrower admissible readings first. No width promise is supplied."""
    chart = recover(N, rows)
    possible = []
    for reading in presentations(chart):
        H = corner_list(reading)
        system = links(chart.n, H)
        if system is not None:
            possible.append((width(system, parts(system)), reading, H))
    for _, reading, H in sorted(possible, key=lambda item: item[0]):
        trace = {}
        answer, w = decide(chart.n, H, k, trace)
        if log is not None:
            log.append((answer, trace))
        if answer == "YES":
            word = reading.lift(w)
            assert not values(rows, point(N, word))
            return answer, word
        if answer == "NO":
            return answer, None
    return "OPEN", None
