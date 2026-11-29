"""Check full switch configurations, constrained SAT and grouped literal native scores."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import re
import shutil
import subprocess

import networkx as nx
import numpy as np

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from clique_permissions_on_a_three_occurrence_cover import CliqueNetwork, PermissionHost, best_inside, cubic_rows
from disjoint_switches_for_almost_regular_half_clique import addressed_permission
from pinned_gate_sign_cnf import zero_pad_rows
from regular_completions_on_half_clique_permissions import factor_cycles, normalized
from signed_exact_cover_component_prints import packet
from two_unresolved_edges_in_regular_half_clique_completions import (
    RoutedCompletion, bounded_occurrences, complete_with_two_candidates,
)


def satisfied(rows, assignment):
    return all(any(assignment[abs(lit)] == (lit > 0) for lit in row) for row in rows)


def routing_controls():
    modes = cycles_seen = marked_checks = populations = repairs = 0
    fixtures = [((1, 2, -3),), ((1, 1, 1), (-1, -1, -1)), ((1, 2, 3), (-1, -2, -3)),
                ((1, 1, -1), (1, -1, 1)), ((-3, 1, -2), (-1, -3, 2))]
    for rows in fixtures:
        variables = sorted({abs(v) for row in rows for v in row})
        for dual in (False, True):
            routed = RoutedCompletion(rows, dual)
            assert routed.n == 96*len(rows)-2
            possible = nx.Graph()
            possible.add_edges_from(routed.forced | routed.optional)
            assert nx.is_connected(possible)
            option_graph = nx.Graph()
            option_graph.add_edges_from(routed.optional)
            assert all(d == 2 for _, d in option_graph.degree())
            assert sorted(map(len, nx.connected_components(option_graph))) == sorted(
                len(a)+len(b) for a, b in routed.switches.values())
            assert not routed.trace_passes(routed.legal_reference())
            assert (routed.half_word(routed.legal_reference()) is not None) == dual
            observed = Counter()
            names = tuple(routed.switches)
            for values in product((False, True), repeat=len(names)):
                settings = dict(zip(names, values, strict=True))
                word = tuple(settings["variable", v] for v in variables)
                factor = routed.factor(settings)
                rings = factor_cycles(routed.n, factor)
                owners = {v: j for j, r in enumerate(rings) for v in r}
                odd = [j for j, r in enumerate(rings) if len(r) % 2]
                a, b = (owners[v] for v in routed.marks)
                assert sorted(odd) == ([] if a == b else sorted((a, b)))
                passes = routed.trace_passes(settings)
                assert (not odd) == (passes != dual)
                assert routed.forced <= factor <= routed.forced | routed.optional
                observed[word] += passes
                marked_checks += 2
                modes += 1
                cycles_seen += len(rings)
            for word in product((False, True), repeat=len(variables)):
                assignment = dict(zip(variables, word, strict=True))
                sat = satisfied(rows, assignment)
                assert observed[word] == (2**len(rows) if sat else 0)
                settings = routed.settings_for(assignment)
                if sat:
                    assert routed.trace_passes(settings) and (routed.half_word(settings) is None) == dual
                    repairs += 1
                else:
                    assert settings is None
                populations += 1
    return modes, cycles_seen, marked_checks, populations, repairs


def clone_controls():
    tables = extensions = bounds = 0
    for source in [((1, 1, 1),), ((1, 1, 1), (-1, -1, -1)),
                   ((1, 1, 2), (-1, -2, -1)), ((1, 2, 3), (-3, -2, 1), (-1, 1, 1))]:
        rows, copies = bounded_occurrences(source)
        used = [v for group in copies.values() for v in group]
        routed = RoutedCompletion(rows)
        assert len(rows) <= 4*len(source) and routed.n <= 384*len(source)-2
        assert max(len(a)+len(b) for a, b in routed.switches.values()) <= 32
        outcomes = Counter()
        for values in product((False, True), repeat=len(used)):
            assignment = dict(zip(used, values, strict=True))
            if satisfied(rows, assignment):
                assert all(len({assignment[v] for v in group}) == 1 for group in copies.values())
                old = tuple(assignment[group[0]] for group in copies.values())
                outcomes[old] += 1
                settings = routed.settings_for(assignment)
                assert routed.trace_passes(settings) and routed.half_word(settings) is not None
                extensions += 1
            tables += 1
        for values in product((False, True), repeat=len(copies)):
            assert outcomes[values] == int(satisfied(source, dict(zip(copies, values, strict=True))))
            bounds += 1
    return tables, extensions, bounds


def independent_completion_solver():
    decisions = factors = assignments = 0
    executable = shutil.which("z3")
    assert executable, "z3 required for the independent partial-graph test"
    for source in [((1, 2, 3),), ((1, 1, 1), (-1, -1, -1)), ((-1, 2, 3), (-2, 1, 1))]:
        for cloned in (False, True):
            rows = bounded_occurrences(source)[0] if cloned else source
            sites = sorted({abs(v) for row in source for v in row})
            possible = any(satisfied(source, dict(zip(sites, word, strict=True)))
                           for word in product((False, True), repeat=len(sites)))
            for dual, want_even in product((False, True), repeat=2):
                routed = RoutedCompletion(rows, dual)
                expected = possible if want_even != dual else True
                edges = sorted(routed.optional)
                named = {e: f"x{i}" for i, e in enumerate(edges)}
                statements = [f"(declare-const {v} Bool)" for v in named.values()]
                statements.extend(f"(declare-const c{v} Bool)" for v in range(routed.n))
                relation = "xor" if want_even else "="
                for a, b in routed.forced:
                    statements.append(f"(assert ({relation} c{a} c{b}))")
                free = [[] for _ in range(routed.n)]
                for (a, b), variable in named.items():
                    statements.append(f"(assert (=> {variable} ({relation} c{a} c{b})))")
                    free[a].append(variable)
                    free[b].append(variable)
                for a, b in (v for v in free if v):
                    statements.append(f"(assert (xor {a} {b}))")
                if not want_even:
                    # An odd union of factor components exists exactly when one component is odd.
                    statements.append("(assert (xor " + " ".join(f"c{i}" for i in range(routed.n)) + "))")
                statements.append("(check-sat)")
                if expected:
                    statements.append("(get-value (" + " ".join(named.values()) + "))")
                out = subprocess.run([executable, "-in"], input="\n".join(statements), check=True,
                                     capture_output=True, text=True).stdout.splitlines()
                assert out[0] == ("sat" if expected else "unsat")
                if expected:
                    model = re.findall(r"\(x(\d+) (true|false)\)", "\n".join(out[1:]))
                    assert len(model) == len(edges)
                    selected = {edges[int(i)] for i, value in model if value == "true"}
                    rings = factor_cycles(routed.n, routed.forced | selected)
                    assert all(len(c) % 2 == 0 for c in rings) == want_even
                    if want_even != dual:
                        assignment = {name[1]: tuple(sorted((a[0], b[1]))) in selected
                                      for name, (a, b) in routed.switches.items() if name[0] == "variable"}
                        assert satisfied(rows, assignment)
                        assignments += 1
                    factors += 1
                decisions += 1
    return decisions, factors, assignments


def small_solver():
    rng = Random(3033)
    partials = finals = accepted = wide = 0
    for n in (4, 6, 8, 10):
        for trial in range(80):
            order = list(range(n))
            rng.shuffle(order)
            ring = normalized(zip(order, order[1:] + order[:1], strict=True))
            unresolved = {e for e in ring if rng.randrange(4)}
            other = set(combinations(range(n), 2)) - unresolved
            if trial % 2:
                rng.shuffle(order)
                base = normalized(zip(order, order[1:] + order[:1], strict=True))
                forced = set(base) - unresolved
            else:
                forced = set(rng.sample(sorted(other), rng.randrange(min(n+1, len(other))+1)))
            edges = tuple(unresolved)
            possible = False
            for bits in range(1 << len(edges)):
                chosen = forced | {e for i, e in enumerate(edges) if bits >> i & 1}
                degree = Counter(v for edge in chosen for v in edge)
                if all(degree[v] == 2 for v in order):
                    model = nx.Graph()
                    model.add_nodes_from(order)
                    model.add_edges_from(chosen)
                    possible |= nx.is_bipartite(model)
                finals += 1
            answer = complete_with_two_candidates(n, forced, unresolved)
            assert (answer is not None) == possible
            if answer is not None:
                factor, chosen = answer
                assert forced <= factor <= forced | unresolved
                assert len(chosen) == n//2 and all(not ({a, b} <= chosen) for a, b in factor)
                accepted += 1
            partials += 1
    # Test the four-cycle procedure on growing path-linked switches, including odd components.
    for groups in range(1, 11):
        n = 4*groups
        optional = {(4*j+i, 4*j+i+1) for j in range(groups) for i in range(3)}
        optional |= {(4*j, 4*j+3) for j in range(groups)}
        for _ in range(12):
            order = list(range(n))
            rng.shuffle(order)
            fixed = set()
            last = n
            for a, b in zip(order[::2], order[1::2], strict=True):
                length = rng.choice((2, 3))
                path = [a, *range(last, last+length-1), b]
                last += length-1
                fixed |= normalized(zip(path, path[1:]))
            if last % 2:
                continue
            ambient = nx.Graph()
            ambient.add_edges_from(fixed | optional)
            possible = all(len(c) % 2 == 0 for c in nx.connected_components(ambient))
            answer = complete_with_two_candidates(last, fixed, optional)
            assert (answer is not None) == possible
            if possible:
                assert len(factor_cycles(last, answer[0])) == nx.number_connected_components(ambient)
            wide += 1
    return partials, finals, accepted, wide


def complete_native_word(n, chosen, missing, expected_loss=0):
    """Construct the entire numbered word, scoring table rows in equal truth-pattern groups."""
    network = CliqueNetwork(n, n//2)
    raw = np.frombuffer(network.evaluate({v+1 for v in chosen}), dtype=np.uint8)
    rows, labels, representatives = cubic_rows(network.rows)
    triples = np.array(rows, dtype=np.int32)
    m = len(rows)
    del rows
    values = np.zeros(4*m+1, dtype=np.uint8)
    values[:m+1] = raw[np.array(labels)]
    del labels
    site_count = 60*m + 3*len(network.edges)
    word = np.zeros(site_count + 1, dtype=np.uint8)
    owners = np.empty(18*m, dtype=np.int32)
    first = np.full(4*m+1, 18*m+1, dtype=np.int32)
    histogram = np.zeros(64, dtype=np.int64)
    offsets = np.array([[(r+j)%6 for j in range(3)] for r in range(6)])
    inside = np.array([best_inside(tuple(mask >> j & 1 for j in range(3))) for mask in range(8)])
    for start in range(0, m, 8192):
        part = triples[start:start+8192]
        count = len(part)
        truth = values[np.abs(part)] ^ (part < 0)
        private = np.arange(m+3*start+1, m+3*(start+count)+1, dtype=np.int32).reshape(-1, 3)
        values[private] = inside[truth @ np.array([1, 2, 4], dtype=np.int32)]
        ring = np.empty((count, 6), dtype=np.int32)
        ring[:, ::2], ring[:, 1::2] = private, part
        occurrences = ring[:, offsets].reshape(-1, 3)
        symbol = np.abs(occurrences)
        block = values[symbol]
        low, high = 18*start, 18*(start+count)
        owners[low:high] = symbol.ravel()
        word[low+1:high+1] = block.ravel()
        np.minimum.at(first, symbol.ravel(), np.arange(low+1, high+1, dtype=np.int32))
        polarity = (occurrences < 0) @ np.array([1, 2, 4], dtype=np.int32)
        values_at_sites = block @ np.array([1, 2, 4], dtype=np.int32)
        histogram += np.bincount(8*polarity + values_at_sites, minlength=64)
    assert int(histogram.sum()) == 6*m
    loss = 0
    for index, times in enumerate(histogram):
        flip, bits = divmod(index, 8)
        valuation = [0, *(bits >> j & 1 for j in range(3))]
        loss += int(times) * old_loss(packet((1, 2, 3), (1,), flip), valuation)
    order = np.argsort(first[1:]) + 1
    assert np.all(first[order] <= 18*m)
    reps = word[18*m+1:30*m+1].reshape(-1, 3)
    reps[:] = values[order, None]
    assert np.all(reps[:, :1] == reps)
    for value in (0, 1):
        loss += int(np.sum(reps[:, 0] == value)) * old_loss(packet((1, 2, 3), (0, 3)), [0, value, value, value])
    owner_value = np.zeros_like(values)
    owner_value[order] = reps[:, 0]
    for start in range(0, len(owners), 65536):
        own = owners[start:start+65536]
        assert np.array_equal(word[start+1:start+len(own)+1], owner_value[own])
    # All 30m cycle implications have equal endpoints; the guard sites and their pads are literal zeros.
    assert not np.any(word[30*m+1:60*m+1])
    loss += 10*m*old_loss(zero_pad_rows((1, 2, 3)), [0, 0, 0, 0])
    assert {v for v in range(n) if word[first[representatives[v+1]]]} == chosen
    for j, (a, b) in enumerate(network.edges):
        enabled = (a-1, b-1) not in missing
        both = a-1 in chosen and b-1 in chosen
        _, final_rows, fields = addressed_permission(n, j, enabled, both)
        assert all(word[site] == v for site, v in fields.items())
        loss += old_loss(final_rows, word)
    assert loss == expected_loss
    return word, 154*m + 8*len(network.edges)


def full_print():
    small = PermissionHost(4, 2)
    chosen = {0, 2}
    missing = {(0, 1), (1, 2), (2, 3), (0, 3)}
    word, small_rows = complete_native_word(4, chosen, missing)
    alternate = small.lift({1, 3})
    alternate.extend([0] * (3*comb(4, 2)))
    assert np.array_equal(word, np.frombuffer(alternate, dtype=np.uint8))
    bits = [int((a-1, b-1) not in missing) for a, b in small.network.edges]
    pins = tuple(small.printed_permissions(bits))
    assert len(small.clauses) + len(pins) == small_rows
    assert old_loss(small.clauses, alternate) + old_loss(pins, alternate) == 0
    routed = RoutedCompletion(((1, -2, 3),))
    settings = routed.settings_for({1: False, 2: True, 3: True})
    chosen = routed.half_word(settings)
    result, total = complete_native_word(routed.n, chosen, routed.factor(settings))
    return small_rows, routed.n, len(result)-1, total, len(chosen)


if __name__ == "__main__":
    print("routed settings, native cycles, marked paths, assignment totals, extracted completions",
          routing_controls(), flush=True)
    print("clone tables, satisfying extensions, exact projected counts", clone_controls(), flush=True)
    print("independent partial-graph decisions, returned factors, decoded SAT assignments",
          independent_completion_solver(), flush=True)
    print("partial inputs, completed masks, recovered factors, four-cycle networks", small_solver(), flush=True)
    print("independent small rows, routed side, all physical bits, grouped full row score, selected sites",
          full_print())
