"""Verify local marked paths, exact loss histograms, thermal marginals and literal scores."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from random import Random

import networkx as nx
import numpy as np

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from check_two_unresolved_edges_in_regular_half_clique_completions import complete_native_word
from clause_loss_over_regular_permission_completions import (
    ClauseCompletions, completion_multiplicity, half_loss_and_repair, source_histogram,
)
from clique_permissions_on_a_three_occurrence_cover import best_inside
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from regular_completions_on_half_clique_permissions import factor_cycles, normalized
from signed_exact_cover_component_prints import packet


def loss(rows, assignment):
    return sum(not any(bool(assignment[abs(v)]) == (v > 0) for v in row) for row in rows)


def bad_edges(factor, selected):
    return sorted((a, b) for a, b in factor if a in selected and b in selected)


def histograms():
    rng = Random(83033)
    modes = boundaries = cells = inversions = activities = draws = 0
    for rows in [((1, 2, 3),), ((1, 1, 1), (-1, -1, -1)), ((1, 2, 3), (-1, -2, -3)),
                 ((1, 2, 3), (-2, 1, -3), (-1, 3, 2))]:
        routed = ClauseCompletions(rows)
        s = len(rows)
        assert routed.n == 94*s
        graph = nx.Graph()
        graph.add_edges_from(routed.forced | routed.optional)
        assert nx.is_connected(graph)
        variables = sorted({abs(v) for row in rows for v in row})
        names = tuple(routed.switches)
        distribution = Counter()
        conditional = defaultdict(Counter)
        source_counts = Counter()
        for values in product((False, True), repeat=len(names)):
            settings = dict(zip(names, values, strict=True))
            factor = routed.factor(settings)
            assignment, decoded = routed.decode_factor(factor)
            assert decoded == settings
            rings = factor_cycles(routed.n, factor)
            owner = {v: j for j, r in enumerate(rings) for v in r}
            by_clause = defaultdict(set)
            for i, mark in enumerate(routed.marks):
                by_clause[owner[mark]].add(i//2)
            assert all(len(owners) == 1 for owners in by_clause.values())
            failed = 0
            for g in range(s):
                a, b = (owner[v] for v in routed.marks[2*g:2*g+2])
                success = routed.clause_passes(g, settings)
                assert (a == b) == success
                assert (len(rings[a]) % 2) == (len(rings[b]) % 2) == (not success)
                failed += not success
                boundaries += 1
            half = sum(len(r)//2 for r in rings)
            assert routed.n//2-half == failed >= loss(rows, assignment)
            key = tuple(assignment[v] for v in variables)
            conditional[key][failed] += 1
            distribution[failed] += 1
            modes += 1
        for key, counts in conditional.items():
            assignment = dict(zip(variables, key, strict=True))
            v = loss(rows, assignment)
            source_counts[v] += 1
            for d in range(s+1):
                assert counts[d] == completion_multiplicity(s, v, d)
                cells += 1
            best = routed.best_settings(assignment)
            factor = routed.factor(best)
            maximum, balanced, repair = half_loss_and_repair(routed.n, factor)
            assert len(maximum) == routed.n//2 - v and len(bad_edges(factor, balanced)) == v
            assert all(len(c)%2 == 0 for c in factor_cycles(routed.n, repair))
            assert len(factor ^ repair) == 4*v
            for t in (Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(3, 2)):
                mass = sum(n * t**d for d, n in counts.items())
                assert mass == (8*t)**v * (2+6*t)**(s-v)
                u = 4*t/(1+3*t)
                assert mass == (2+6*t)**s * u**v
                sample = routed.sample_selectors(assignment, t, rng)
                assert routed.decode_factor(routed.factor(sample))[0] == assignment
                activities += 1
                draws += 1
        hist = [distribution[j] for j in range(s+1)]
        assert source_histogram(hist) == tuple(source_counts[j] for j in range(s+1))
        assert sum(hist) == 2**(len(variables) + 3*s)
        inversions += 1
    return modes, boundaries, cells, inversions, activities, draws


def labeled_factors(n):
    """Generate each labelled two-factor by starting cycles at their smallest vertex."""
    def visit(sites):
        if not sites:
            yield frozenset()
            return
        a = min(sites)
        for length in range(3, len(sites)+1):
            for ordered in permutations(sites-{a}, length-1):
                if ordered[0] > ordered[-1]:
                    continue
                cycle = (a, *ordered)
                edges = normalized(zip(cycle, cycle[1:] + cycle[:1], strict=True))
                for rest in visit(sites-set(cycle)):
                    yield edges | rest
    return visit(set(range(n)))


def distances():
    nearest = half_sets = powers = 0
    for n in (4, 6, 8):
        all_factors = list(labeled_factors(n))
        assert len(all_factors) == len(set(all_factors))
        even = [f for f in all_factors if all(len(r)%2 == 0 for r in factor_cycles(n, f))]
        for i, f in enumerate(all_factors):
            if n == 8 and i % 19:
                continue
            maximum, half, target = half_loss_and_repair(n, f)
            deficit = n//2 - len(maximum)
            assert not bad_edges(f, maximum) and len(half) == n//2
            direct = [len(bad_edges(f, set(selected))) for selected in combinations(range(n), n//2)]
            assert min(direct) == len(bad_edges(f, half)) == deficit
            assert min(len(f ^ other) for other in even) == len(f ^ target) == 4*deficit
            half_sets += len(direct)
            nearest += len(even)
    for s in range(1, 17):
        for a in range(s+1):
            profile = [completion_multiplicity(s, a, d) for d in range(s+1)]
            assert sum(profile) == 8**s
            for base in (2, 3, 11):
                t = Fraction(1, base)
                assert sum(k*t**d for d, k in enumerate(profile)) == (8*t)**a * (2+6*t)**(s-a)
                powers += 1
    return nearest, half_sets, powers


def conditional_draws():
    class Ticket:
        def __init__(self, value, total):
            self.value = value
            self.total = total

        def randrange(self, stop):
            assert stop == self.total
            return self.value

    routed = ClauseCompletions(((1, -2, 3),))
    ticks = weights = 0
    for values in product((False, True), repeat=3):
        assignment = dict(zip((1, 2, 3), values, strict=True))
        for t in (Fraction(0), Fraction(1, 5), Fraction(2, 3), Fraction(4, 3)):
            expected = {}
            for bits in product((False, True), repeat=3):
                settings = {("variable", v): x for v, x in assignment.items()}
                settings.update({("merge", 0, j): x for j, x in enumerate(bits)})
                rings = factor_cycles(routed.n, routed.factor(settings))
                even = all(len(c) % 2 == 0 for c in rings)
                expected[bits] = t.denominator if even else t.numerator
            total = sum(expected.values())
            if not total:
                try:
                    routed.sample_selectors(assignment, t, Ticket(0, 0))
                except ValueError:
                    continue
                raise AssertionError("zero conditional mass must be reported")
            observed = Counter()
            for i in range(total):
                settings = routed.sample_selectors(assignment, t, Ticket(i, total))
                observed[tuple(settings["merge", 0, j] for j in range(3))] += 1
                ticks += 1
            assert all(observed[bits] == count for bits, count in expected.items())
            weights += len(expected)
    return ticks, weights


def edge_index(n, a, b):
    return a*(2*n-a-1)//2 + b-a-1


def twelve_failing_rows(n):
    """Return the actual numbered failures in the six threshold copies of the empty selection."""
    source = 7*comb(n, 2) + 1
    private = best_inside((0, 0, 0))
    pattern = [v for bit in private for v in (bit, 0)]
    failures = []
    for copy in range(6):
        for k in range(6):
            p = 6*(6*(source-1)+copy) + k
            sites = tuple(range(3*p+1, 3*p+4))
            rows = packet(sites, (1,), 0)
            field = {site: pattern[(k+i)%6] for i, site in enumerate(sites)}
            for j, row in enumerate(rows):
                if old_loss((row,), field):
                    failures.append((5*p+j+1, row, field))
    assert len(failures) == 12
    return failures


def native_and_gap():
    routed = ClauseCompletions(((1, 2, 3),))
    factor = routed.factor(routed.best_settings({1: False, 2: False, 3: False}))
    _, half, _ = half_loss_and_repair(routed.n, factor)
    denied, = bad_edges(factor, half)
    correct, total = complete_native_word(routed.n, half, factor, 1)
    j = edge_index(routed.n, *denied)
    _, rows, _ = addressed_permission(routed.n, j, False, True)
    assert old_loss(rows, correct) == 1
    size = len(correct) - 1
    del correct
    empty, same = complete_native_word(routed.n, set(), factor, 12)
    assert total == same
    for _, row, field in twelve_failing_rows(routed.n):
        assert all(empty[i] == value for i, value in field.items()) and old_loss((row,), empty) == 1
    del empty
    # All eight proper signs on shared variables cost one at every assignment; repeat thirteen times.
    source = [tuple(v if positive else -v for v, positive in zip((1, 2, 3), polarity, strict=True))
              for polarity in product((False, True), repeat=3)] * 13
    large = ClauseCompletions(source)
    verified = rejection_rows = 0
    for values in product((False, True), repeat=3):
        a = dict(zip((1, 2, 3), values, strict=True))
        f = large.factor(large.best_settings(a))
        largest, balanced, _ = half_loss_and_repair(large.n, f)
        bad = bad_edges(f, balanced)
        assert loss(source, a) == large.n//2-len(largest) == len(bad) == 13
        for edge in bad:
            base, rows, bits = addressed_permission(large.n, edge_index(large.n, *edge), False, True)
            assert base > 0 and old_loss(rows, bits) == 1
            rejection_rows += len(rows)
        verified += 1
    failures = twelve_failing_rows(large.n)
    final = 154*24*(7*comb(large.n, 2) + 1) + 8*comb(large.n, 2)
    assert max(index for index, _, _ in failures) < final
    # A stronger non-flat promise bound uses n <= 3s and u = 2^-40.
    u = Fraction(1, 2**40)
    t = u/(4-3*u)
    assert t == Fraction(1, 4*2**40-3)
    assert (2**3)**32 * u**3 == Fraction(1, 2**24)
    return size, 2*total, large.n, verified, rejection_rows, len(failures), final


if __name__ == "__main__":
    print("legal completions, local boundary pairs, conditional counts, inversions, activities, draws",
          histograms(), flush=True)
    print("nearest regular comparisons, half sets, exact polynomial moments", distances(), flush=True)
    print("rational conditional draw tickets and factor probabilities", conditional_draws(), flush=True)
    print("bits per full word, two grouped scores, large side, signed words, pin rows, empty failures, final row",
          native_and_gap())
