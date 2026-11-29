"""Exact explanation counts on scrambled degree-six lifts with one shared address bit."""

from collections import Counter
from itertools import product
from random import Random

from check_matching_errors_in_four_lift_quartets import native_scores
from check_matching_offsets_on_four_lift_components import signed_input
from matching_offsets_on_four_lift_components import MatchingOffsets


def backbone(k, shared):
    """Every triple has a private third-shore fiber, so the base rows are independent."""
    if k < 3:
        raise ValueError("the cyclic fixture needs at least three blocks")
    groups, marks = [], {}
    for i in range(k):
        a, b, c = i, k+i, 2*k+i
        a_next, b_next = (i+1) % k, k+(i+1) % k
        if shared:
            u, v = 3*k+i, 4*k+i
            clean = [(a, u, 5*k+i), (a_next, u, 6*k+i),
                     (v, b, 7*k+i), (v, b_next, 8*k+i)]
        else:
            clean = [(a, b_next, 3*k+i), (a, k+(i+2) % k, 4*k+i)]
        groups.extend((edge, 0) for edge in clean)
        marks[len(groups)] = 0
        groups.append(((a, b, c), 0))
    return groups, marks


def literals(received):
    return [tuple(received.names[a >> 1] * (-1 if a & 1 else 1)
                  for a in received.letters[3*j:3*j+3]) for j in range(received.size)]


def score(rows, word):
    true_counts = [sum(word[abs(v)] ^ (v < 0) for v in row) for row in rows]
    errors = tuple(i for i, n in enumerate(true_counts) if n % 2 == 0)
    return true_counts.count(0), errors


def fits(evidence, word, errors):
    return all((sum(word[v] for v in names) + sum(i in errors for i in flags)) % 2 == rhs
               for names, flags, rhs in evidence)


def check_draw(received, rows, charts, evidence, rng, totals, physical=False):
    word, listed = charts.draw(rng)
    loss, errors = score(rows, word)
    assert tuple(sorted(listed)) == errors and fits(evidence, word, errors)
    used = [abs(lit) for i in errors for lit in rows[i]]
    assert len(set(used)) == len(used)
    totals["complete_draws"] += 1
    if physical:
        for decorated in (False, True):
            n, native_loss = native_scores(received, word, decorated)
            assert native_loss == loss
            totals["native_clauses"] += n


def small_controls(totals):
    from affine_evidence_on_four_lift_explanations import ExplanationCharts

    groups = [((0, 3, 5), 0), ((1, 2, 5), 0), ((0, 2, 4), 0)]
    received, planted, _, _ = signed_input(groups, {2: 0}, 49181)
    rows = literals(received)
    attainable = []
    for values in product((0, 1), repeat=len(received.names)):
        word = dict(zip(received.names, values))
        _, errors = score(rows, word)
        sites = [abs(v) for i in errors for v in rows[i]]
        if len(set(sites)) == len(sites):
            attainable.append((word, errors))
    assert len(attainable) == 32 and len({e for _, e in attainable}) == 2
    rng = Random(429)
    r = next(iter(planted))
    names = tuple(map(abs, rows[r]))
    rhs = 1 ^ (sum(lit < 0 for lit in rows[r]) % 2)
    conditions = [(), ((names, (r,), rhs),), ((names, (r,), 1 ^ rhs),)]
    for _ in range(40):
        conditions.append(tuple((tuple(rng.sample(received.names, rng.randrange(4))),
                                 tuple(rng.sample(range(len(rows)), rng.randrange(4))),
                                 rng.randrange(2)) for _ in range(1+rng.randrange(3))))
    for evidence in conditions:
        kept = [(w, e) for w, e in attainable if fits(evidence, w, e)]
        charts = ExplanationCharts(received, evidence)
        assert charts.raw_count == len(kept) and charts.list_count == len({e for _, e in kept})
        expected = {(tuple(w[v] for v in received.names), e) for w, e in kept}
        decoded = set()
        for index in range(charts.raw_count):
            w, e = charts.word_at(index)
            decoded.add((tuple(w[v] for v in received.names), tuple(sorted(e))))
        assert decoded == expected
        totals["exhaustive_ranked_atoms"] += len(decoded)
        if kept:
            check_draw(received, rows, charts, evidence, rng, totals)
        totals["brute_evidence_systems"] += 1
    totals["exhaustive_raw_words"] += 2 ** len(received.names)


def cyclic_controls(totals, k, shared, seed):
    from affine_evidence_on_four_lift_explanations import ExplanationCharts

    base, marks = backbone(k, shared)
    received, planted, labels, _ = signed_input(base, marks, seed)
    rows = literals(received)
    assert len(rows) == (20 if shared else 12)*k
    assert len(received.fibers) == (9 if shared else 5)*k
    assert {frozenset(p) for p in received.fibers} == {
        frozenset(labels[i:i+2]) for i in range(0, len(labels), 2)}
    assert max(Counter(abs(v) for row in rows for v in row).values()) == 6
    offsets = MatchingOffsets(received)
    assert len(offsets.locations) == k + int(shared)
    assert len(offsets.directions) == k + 1 + int(shared)
    assert not offsets.base_checks()
    charts = ExplanationCharts(received)
    assert charts.split_rank == int(shared)
    assert charts.list_count == 1 << (k + int(shared))
    multiplicity = 1 << ((4 if shared else 2)*k + 1)
    assert charts.raw_count == charts.list_count * multiplicity

    rng = Random(seed + 1741)
    check_draw(received, rows, charts, (), rng, totals, physical=True)
    first, last = min(planted), max(planted)
    names = tuple(map(abs, rows[first]))
    rhs = 1 ^ (sum(lit < 0 for lit in rows[first]) % 2)
    # The first raw-row parity equals its received RHS plus its error indicator.
    # Asking that it disagree with the last marked-row indicator forces h=0
    # and distinct private address bits in those two blocks.
    cross = ((names, (last,), 1 ^ rhs),)
    for pinned in (False, True):
        evidence = cross + (((names[:1], (), 1),) if pinned else ())
        conditional = ExplanationCharts(received, evidence)
        assert conditional.list_count == 1 << (k-1)
        assert conditional.raw_count == conditional.list_count * multiplicity // (1 + pinned)
        check_draw(received, rows, conditional, evidence, rng, totals, physical=True)
    totals["cyclic_instances"] += 1
    totals["distinct_cyclic_rows"] += len(rows)


def run():
    totals = Counter()
    small_controls(totals)
    for k, shared, seed in product((3, 8, 16), (False, True), (171, 302)):
        cyclic_controls(totals, k, shared, seed)
    return totals


if __name__ == "__main__":
    for name, count in run().items():
        print(name, count)
