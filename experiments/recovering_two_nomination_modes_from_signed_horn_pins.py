"""Recover two unknown port subcubes and select their orientations from the signed requests."""

from collections import Counter
from functools import cache
from itertools import combinations, product

from clause_transversals_from_signed_horn_region_queries import NominationRegions
from quadratic_horn_weights_on_signed_pivot_clauses import literal_weight, pair_orientation, qhorn_word
from tolerant_qhorn_charts_for_the_recovered_sat_clauses import approximate_chart


def two_boxes(ports, horn_top, extend):
    """Read a union of at most two axis-aligned subcubes, including their compulsory bits."""
    ports = tuple(sorted(ports))
    ground = frozenset(ports)
    empty = frozenset()
    if not extend(empty, empty):
        return ()

    def hull(ones, zeros):
        high, low = set(ones), set(zeros)
        for v in ports:
            if v in ones or v in zeros:
                continue
            if not extend(ones | {v}, zeros):
                low.add(v)
            elif not extend(ones, zeros | {v}):
                high.add(v)
        return frozenset(high), frozenset(low)

    def contains_only_models(box):
        ones, zeros = box
        free = ground-ones-zeros
        top = ones | (free & horn_top)
        return all(extend(exact, ground-exact) for exact in [top]+[top ^ {v} for v in sorted(free)])

    complete = hull(empty, empty)
    if contains_only_models(complete):
        return (complete,)
    candidates = set()
    for v in ports:
        pin = frozenset((v,))
        for ones, zeros in ((pin, empty), (empty, pin)):
            if extend(ones, zeros):
                high, low = hull(ones, zeros)
                candidates.add((high, low))
                candidates.add((high-pin, low-pin))
    boxes = []
    order = lambda pair: (len(pair[0])+len(pair[1]), tuple(sorted(pair[0])), tuple(sorted(pair[1])))
    for high, low in sorted(candidates, key=order):
        if any(h <= high and l <= low for h, l in boxes):
            continue
        if contains_only_models((high, low)):
            boxes.append((high, low))
    for first, second in combinations(boxes, 2):
        # A word outside the union must reverse one fixed coordinate in each box.
        witnesses = []
        for high, low in (first, second):
            witnesses.append([(empty, frozenset((v,))) for v in sorted(high)] +
                             [(frozenset((v,)), empty) for v in sorted(low)])
        for (a, b), (c, d) in product(*witnesses):
            yes, no = a | c, b | d
            if not yes & no and extend(yes, no):
                break
        else:
            return first, second
    raise ValueError("the exact Horn projection is not a union of at most two nomination boxes")


def recovered_boxes(system):
    boxes = []
    calls = 0
    for ports, region in system.regions:
        @cache
        def extend(positive, negative):
            pins = {v: 1-system.center[v] for v in positive}
            pins.update({v: system.center[v] for v in negative})
            return region.bits(pins) is not None

        top = {v for v in ports if system.center[v] == region.gauge[region.index[v]-1]}
        faces = two_boxes(ports, top, extend)
        if not faces:
            return None, calls+extend.cache_info().misses
        boxes.append(faces)
        calls += extend.cache_info().misses
    return boxes, calls


def orientation_clauses(system, boxes, corner_cost):
    # None is always available. Zero is a dead nomination site.
    allow = dict.fromkeys(system.center, None)
    must = dict.fromkeys(system.center, 0)

    def truth(flags, name):
        if all(flags):
            return None
        if not any(flags):
            return 0
        return -name if flags[0] else name

    for i, ((ports, _), faces) in enumerate(zip(system.regions, boxes, strict=True), 1):
        for v in ports:
            allow[v] = truth([v not in low for _, low in faces], i)
            must[v] = truth([v in high for high, _ in faces], i)
    rows, prices = [], []
    fixed = 0

    def add(values, price):
        nonlocal fixed
        if None in values:
            return
        row = values-{0}
        if any(-l in row for l in row):
            return
        if row:
            rows.append(tuple(sorted(row, key=abs)))
            prices.append(price)
        else:
            fixed += price

    def neg(l):
        if l is None:
            return 0
        return None if not l else -l

    for scope, price in zip(system.colors, system.weights, strict=True):
        add({allow[v] for v in scope}, price)
        for a, b in combinations(scope, 2):
            pair_cost = max(corner_cost(scope, {a, b}), corner_cost(scope, set(scope)))
            add({neg(must[a]), neg(must[b])}, pair_cost)
    return allow, must, rows, prices, fixed


def tolerant_mode_chart(rows, prices):
    direct, omitted = pair_orientation(rows)
    if not omitted:
        return direct, 0
    last = max(direct)
    padded = []
    for row in rows:
        extra = tuple(range(last+1, last+4-len(row)))
        last += len(extra)
        padded.append(row+extra)
    weights, _, _ = approximate_chart(padded, prices)
    weights = {v: weights[v] for v in direct}
    price = sum(w for row, w in zip(rows, prices) if sum(literal_weight(l, weights) for l in row) > 2)
    old_price = sum(prices[i] for i in omitted)
    return (direct, old_price) if old_price < price else (weights, price)


def two_mode_word(tables, *, rows=None):
    if rows is not None:
        rows = tuple(rows)
    system = NominationRegions(tables, rows=rows)
    boxes, calls = recovered_boxes(system)
    if boxes is None:
        return None
    counts = None if rows is None else Counter(tuple(sorted(r, key=abs)) for r in rows)

    def corner_cost(scope, sites):
        if counts is None:
            return 1
        row = tuple(-v if system.center[v] ^ (v in sites) else v for v in sorted(scope))
        return counts[row]

    allow, must, clauses, prices, fixed = orientation_clauses(system, boxes, corner_cost)
    modes = {}
    discarded = 0
    if clauses:
        weights, discarded = tolerant_mode_chart(clauses, prices)
        kept = [row for row in clauses if sum(literal_weight(l, weights) for l in row) <= 2]
        modes = qhorn_word(kept, weights)
        if modes is None:
            return None
    chosen = set()
    lost = 0

    def enabled(l):
        return l is None or bool(l) and modes.get(abs(l), 0) == (l > 0)

    for scope in system.colors:
        active = [v for v in scope if enabled(must[v])]
        if not active:
            active = [v for v in scope if enabled(allow[v])][:1]
        chosen.update(active)
        if len(active) != 1:
            lost += corner_cost(scope, set(active))
    if lost > fixed+discarded:
        raise ArithmeticError("the missed nomination weight exceeded the q-Horn deletion price")
    word = system.pins(system.center, chosen)
    for ports, region in system.regions:
        inside = region.solve(system.pins(ports, chosen))
        if inside is None:
            raise ArithmeticError("a selected subcube word did not extend inside its own region")
        word.update(inside)
    return word, lost, (len(boxes), len(clauses), fixed, discarded, calls)
