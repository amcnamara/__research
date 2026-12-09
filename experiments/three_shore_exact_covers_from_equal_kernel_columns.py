"""Fold indexed three-shore choices forced equal by binary parity, then solve read-two rows."""

from collections import Counter
from dataclasses import dataclass
from itertools import product

from matching_projected_tables_on_numbered_sat_squares import matching_bits, maximal_tables
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets
from visible_sharing import kernel_basis


@dataclass
class KernelDecision:
    status: str
    selected: set | None
    dimension: int
    classes: int
    constraints: int
    max_uses: int


def kernel_signatures(triples, q):
    rows = []
    for coordinate in range(3):
        groups = buckets(triples, range(len(triples)), coordinate)
        if set(groups) != set(range(q)) or any(len(es) != 3 for es in groups.values()):
            raise ValueError("expected three cubic shores")
        rows.extend(tuple(edges) for edges in groups.values())
    masks = [sum(1 << e for e in row) for row in rows]
    basis = kernel_basis(masks, len(triples))
    signatures = [0]*len(triples)
    for i, direction in enumerate(basis):
        while direction:
            bit = direction & -direction
            signatures[bit.bit_length()-1] |= 1 << i
            direction ^= bit
    return rows, signatures, len(basis)


def kernel_matching(q, triples):
    rows, signatures, dimension = kernel_signatures(triples, q)
    classes = {s: i for i, s in enumerate(sorted(set(signatures)), 1)}
    names = [classes[s] for s in signatures]
    tests = {}
    if 0 in classes:
        # The all-one vector is a particular odd solution on a cubic source.
        tests[(classes[0],)] = {(1,)}
    for row in rows:
        labels = [names[e] for e in row]
        scope = tuple(sorted(set(labels)))
        weights = [labels.count(v) for v in scope]
        allowed = {b for b in product((0, 1), repeat=len(scope))
                   if sum(w*x for w, x in zip(weights, b, strict=True)) == 1}
        tests[scope] = tests.get(scope, allowed) & allowed
    try:
        reduced = maximal_tables(tests)
    except ValueError as exc:
        if "empty" not in str(exc):
            raise
        return KernelDecision("infeasible", None, dimension, len(classes), len(tests), 0)
    occurrences = Counter(v for scope in reduced for v in scope)
    max_uses = max(occurrences.values(), default=0)
    stats = dimension, len(classes), len(reduced), max_uses
    if max_uses > 2:
        return KernelDecision("above two uses", None, *stats)
    try:
        word = matching_bits(len(classes), tests)
    except ValueError as exc:
        if "no perfect matching" not in str(exc):
            raise
        return KernelDecision("infeasible", None, *stats)
    selected = {e for e, v in enumerate(names) if word[v]}
    if any(sum(e in selected for e in row) != 1 for row in rows):
        raise AssertionError("the folded matching failed an original three-shore equation")
    return KernelDecision("perfect", selected, *stats)


def compact_kernel_word(received):
    model = RainbowSource(received)
    decision = kernel_matching(model.q, model.triples)
    if decision.selected is None:
        return decision, None
    word = model.old_word(decision.selected)
    if any(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in model.source.rows):
        raise AssertionError("the recovered cover failed a signed source clause")
    return decision, word
