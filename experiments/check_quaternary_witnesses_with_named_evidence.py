"""Compare conditioned full named words with exhaustive literal witnesses."""

from copy import copy
from itertools import combinations, product
from random import Random

from check_sampling_closed_quaternary_additions import cycle_matching, make_rows
from check_sat_loss_at_five_row_junctions import literal_masks, loss
from eliminating_closed_quaternary_components import QuotientElimination
from quaternary_witnesses_with_named_evidence import NamedWitnessEvidence
from sampling_closed_quaternary_additions import ClosedQuaternaryLaw, DIGITS


def matches(word, evidence):
    return all((word >> (name-1)) & 1 == bit for name, bit in evidence.items())


def literal_witnesses(law):
    masks = literal_masks(law.rows)
    witnesses = set()
    for seed in product(DIGITS, repeat=len(law.chords)):
        values = law.tree_trial(seed)
        if values is None:
            continue
        for padding in range(1 << len(law.padding)):
            word = law.named_word(values, padding)
            assert not loss(masks, word) and word not in witnesses
            witnesses.add(word)
    return witnesses


def small_cases():
    rng = Random(4971)
    counts = ranks = zeros = splits = 0
    for general, cross in ((False, set()), (True, {0, 2}), (True, set(range(6)))):
        rows = make_rows(list(combinations(range(4), 2)), cross, rng, general=general)
        rows = tuple(tuple((1 if x > 0 else -1)*(abs(x) + (abs(x) >= 3))
                           for x in row) for row in rows)
        names = max(abs(x) for row in rows for x in row)+1
        law = ClosedQuaternaryLaw(rows, names=names)
        assert law.padding == (3, names)
        witnesses = literal_witnesses(law)
        assert witnesses
        order = list(reversed(range(len(law.roots))))
        first, second = law.tables[:2]
        shared = next(iter(set(first.ports) & set(second.ports)))
        triple = (law.registers[shared][1], first.helpers[0], second.helpers[-1])
        evidence_sets = [{}]
        for name, bit in product(range(1, names+1), (0, 1)):
            evidence_sets.append({name: bit})
        for nameset in (triple, (first.helpers[0], first.helpers[1], law.padding[-1]),
                        (*law.registers[shared], first.helpers[-1], law.padding[0])):
            evidence_sets.extend(dict(zip(nameset, values))
                                 for values in product((0, 1), repeat=len(nameset)))
        old_pivots = law.pivot.copy()
        for evidence in evidence_sets:
            conditional = NamedWitnessEvidence(law, evidence, order)
            assert conditional.width <= conditional.original_width+3*len(evidence)
            assert law.pivot == old_pivots
            expected = {w for w in witnesses if matches(w, evidence)}
            assert conditional.count() == len(expected)
            counts += 1
            splits += conditional.elimination.law is not law
            if not expected:
                zeros += 1
                try:
                    conditional.draw(rng)
                except ValueError:
                    continue
                raise AssertionError("empty evidence fiber produced a draw")
            if len(evidence) != 1:
                actual = {conditional.unrank(i) for i in range(len(expected))}
                assert actual == expected
                ranks += len(actual)
            else:
                assert conditional.unrank(0) in expected
                assert conditional.unrank(len(expected)-1) in expected
                ranks += 2
            assert conditional.draw(rng) in expected
    assert zeros and splits
    return counts, ranks, zeros, splits


def growing_case():
    rng = Random(841)
    edges = cycle_matching(32)
    rows = make_rows(edges, set(), rng)
    names = max(abs(x) for row in rows for x in row)+3
    law = ClosedQuaternaryLaw(rows, names=names)
    assert len(law.roots) == 1
    original_pivots = set(law.pivot.values())
    # Test a second presentation in which several original tree edges were
    # deliberately held out before the named-evidence code sees the network.
    split = copy(law)
    split._forest(excluded=set(law.free) | set(sorted(original_pivots)[:3]))
    assert len(split.roots) == 4
    results = []
    test_edge = min(original_pivots.intersection(split.pivot.values()))
    for instance in (law, split):
        v = instance.graph.uses[test_edge][0][0]
        table = instance.tables[v]
        zero = instance.named_word(dict.fromkeys(instance.graph.edges, 0))
        helper = table.helpers[-1]
        evidence = {instance.registers[test_edge][1]: 0, instance.padding[1]: 1}
        total = NamedWitnessEvidence(instance, evidence)
        children = [NamedWitnessEvidence(instance, {**evidence, helper: bit})
                    for bit in (0, 1)]
        assert sum(c.count() for c in children) == total.count()
        expected_value = (zero >> (helper-1)) & 1
        child = children[expected_value]
        assert child.count() and child.width <= child.original_width+len(child.exposed)
        masks = literal_masks(rows)
        for rank in (0, child.count()//2, child.count()-1):
            word = child.unrank(rank)
            assert not loss(masks, word) and matches(word, {**evidence, helper: expected_value})
        pad_only = NamedWitnessEvidence(instance, {instance.padding[2]: 0})
        assert pad_only.elimination.law is instance
        assert pad_only.count() == 4*QuotientElimination(instance).count()
        results.append((total.count(), child.count()))
    assert results[0] == results[1]
    return len(rows), results[0]


if __name__ == "__main__":
    print("exact fibers, ranks, empty fibers and split forests", small_cases(), flush=True)
    print("growing signed rows and exact named counts", growing_case(), flush=True)
