"""Compare exact flow norms, actual signed oracles and complete native words."""

from fractions import Fraction
from itertools import chain, combinations, product
from math import ceil, sqrt
from random import Random

import numpy as np

from check_clique_permissions_on_a_three_occurrence_cover import old_loss
from clique_permissions_on_a_three_occurrence_cover import PermissionHost
from negative_span_witnesses_on_local_tuple_permissions import TuplePermissions
from signed_checks_on_minimal_tuple_permissions import SingletonChecks
from signed_span_programs_on_fixed_graph_permissions import in_span


def exhaustive_tables():
    decisions = positives = negatives = outside = erasures = compulsory = 0
    for alphabet, scopes in (
        (2, ((), (0,), (0,))), (3, ((0,), (0,), (1,))),
        (2, ((0, 1), (1, 2))), (2, ((0, 1), (0, 2), (0, 3))),
    ):
        table = TuplePermissions(scopes, alphabet)
        checks = SingletonChecks(table)
        witnesses = {table.singletons(a): a for a in table.assignments()}
        for word in range(1 << len(table.entries)):
            feasible = any(a & word == a for a in witnesses)
            live = checks.live(word)
            answer = checks.named_choices(word)
            assert (answer is not None) == all(live) == (word in witnesses)
            if answer is not None:
                assert answer[1] == witnesses[word]
                positives += 1
                forced = {clause[allowed[0]][0]
                          for clause, allowed in zip(checks.clauses, live, strict=True)
                          if len(allowed) == 1 and clause[allowed[0]][1] == 0}
                assert forced == {i for i in range(len(table.entries)) if not word >> i & 1}
                compulsory += len(forced)
                for i in range(len(table.entries)):
                    if word >> i & 1:
                        smaller = word ^ (1 << i)
                        assert not any(a & smaller == a for a in witnesses)
                        erasures += 1
            elif feasible:
                outside += 1
            else:
                negatives += 1
            decisions += 1
        # The signed extension rejects feasible supersets outside the promise.
        if len(witnesses) > 1:
            full = (1 << len(table.entries)) - 1
            assert checks.named_choices(full) is None and all(a & full == a for a in witnesses)
    return decisions, positives, negatives, outside, erasures, compulsory


def matrix_norms():
    rng = Random(63033)
    field_tests = omitted = primal = dual = objectives = debits = 0
    for scopes in (((0,), (0,)), ((0, 1), (1, 2)), ((0,), (0,), (0,), (0,))):
        table = TuplePermissions(scopes, 2)
        checks = SingletonChecks(table)
        target, rows = checks.matrix()
        matrix = np.array([row for _, row in rows], dtype=float)
        target_array = np.array(target, dtype=float)
        words = set(range(1 << len(table.entries))) if len(table.entries) <= 4 else {
            0, (1 << len(table.entries)) - 1,
            *(rng.randrange(1 << len(table.entries)) for _ in range(56)),
        }
        minima = {table.singletons(a) for a in table.assignments()}
        words.update(minima)
        for word in sorted(words):
            active = [i for i, ((a, b), _) in enumerate(rows) if (word >> a & 1) == b]
            ok = word in minima
            for prime in (2, 3, 5):
                assert in_span((target, rows), word, prime) == ok
                field_tests += 1
            if ok:
                flow = checks.minimum_flow(word)
                assert checks.minimum_potential(word) is None
                assert all(flow[i] == 0 for i in set(range(len(rows))) - set(active))
                assert list(np.array(flow, dtype=object) @ matrix.astype(int)) == target
                exact = sum(c * c for c in flow)
                least, *_ = np.linalg.lstsq(matrix[active].T, target_array, rcond=None)
                assert abs(np.dot(least, least) - float(exact)) < 1e-8
                primal += 1
                for bit in range(len(table.entries)):
                    if word >> bit & 1:
                        y = word ^ (1 << bit)
                        potential = checks.minimum_potential(y)
                        scores = matrix.astype(int) @ np.array(potential, dtype=object)
                        expense = sum(score * score for score in scores)
                        own = sum(flow[i] ** 2 for i, (label, _) in enumerate(rows)
                                  if label == (bit, 1))
                        assert own * expense >= 1
                        debits += 1
                    else:
                        dropped = [(label, row) for label, row in rows if label != (bit, 0)]
                        for prime in (2, 3):
                            assert not in_span((target, dropped), word, prime)
                            omitted += 1
            else:
                potential = checks.minimum_potential(word)
                assert checks.minimum_flow(word) is None
                assert potential[0] - potential[-1] == 1
                scores = matrix.astype(int) @ np.array(potential, dtype=object)
                assert all(scores[i] == 0 for i in active)
                exact = sum(v * v for v in scores)
                # Independently minimize ||A h|| with target dot h = 1, A_live h = 0.
                gauge = np.zeros(len(target))
                gauge[-1] = 1
                equations = np.vstack((target_array, gauge, matrix[active]))
                rhs = np.zeros(len(active) + 2)
                rhs[0] = 1
                particular, *_ = np.linalg.lstsq(equations, rhs, rcond=None)
                _, singular, vt = np.linalg.svd(equations, full_matrices=True)
                kernel = vt[np.count_nonzero(singular > 1e-9):].T
                displacement, *_ = np.linalg.lstsq(matrix @ kernel, -matrix @ particular, rcond=None)
                best = matrix @ (particular + kernel @ displacement)
                assert abs(np.dot(best, best) - float(exact)) < 1e-8
                dual += 1
            objectives += 1
    return field_tests, omitted, primal, dual, objectives, debits


def coherent_checks():
    erased = phase_cells = success_tests = 0
    for scopes in (((0,), (0,)), ((0, 1), (1, 2))):
        tables = TuplePermissions(scopes, 2)
        checks = SingletonChecks(tables)
        count = len(checks.clauses)
        widths = max(map(len, checks.clauses))
        for word in range(1 << len(tables.entries)):
            violated = []
            for clause in checks.clauses:
                # Coherently gather the named bits, flag a failed check, then erase the work.
                addresses = [i for i, _ in clause] + [len(tables.entries)] * (widths - len(clause))
                work = sum((word >> a & 1) << j for j, a in enumerate(addresses))
                sign = -1 if all((work >> j & 1) != b for j, (_, b) in enumerate(clause)) else 1
                for j, a in reversed(list(enumerate(addresses))):
                    work ^= (word >> a & 1) << j
                assert work == 0
                violated.append(sign < 0)
                phase_cells += 1
            assert violated == [not a for a in checks.live(word)]
            # Apply the direct reflection in the uniform state on actual clause addresses.
            jmax = ceil(2 * sqrt(count))
            amplitudes = np.ones(count) / sqrt(count)
            flags = np.array(violated)
            direct = np.dot(amplitudes[flags], amplitudes[flags])
            total = 0.0
            for _ in range(jmax):
                total += np.dot(amplitudes[flags], amplitudes[flags])
                amplitudes[flags] *= -1
                amplitudes = 2 * np.mean(amplitudes) - amplitudes
            single = (direct + total / jmax) / 2
            assert (1 - (1 - single) ** 6 >= 2/3) if any(violated) else single == 0
            success_tests += 1
        for assignment in tables.assignments():
            word = tables.singletons(assignment)
            selected = [i for i in range(len(tables.entries)) if word >> i & 1]
            for i in selected:
                fewer = word ^ (1 << i)
                # On this subproblem one tuple lookup is one erased-scope lookup, or a constant.
                for a, (scope, _) in enumerate(tables.entries):
                    simulated = (word >> a & 1) & int(scope != tables.entries[i][0])
                    assert simulated == (fewer >> a & 1)
                    erased += 1
    return phase_cells, success_tests, erased


def native_words():
    decoded = clauses = literal_bits = toggle_checks = off_domain = 0
    for side, scopes, ports in (
        (4, ((0,),), ((0, 3), (1, 3))),
        (6, ((0,), (0,)), ((0, 5), (1, 5), (2, 5), (3, 5))),
        (6, ((0, 1),), ((0, 5), (1, 5), (2, 5), (3, 5))),
    ):
        tables = TuplePermissions(scopes, 2)
        checks = SingletonChecks(tables)
        graph = tables.projection(side, ports)
        host = PermissionHost(side, side // 2)
        edges = tuple((a - 1, b - 1) for a, b in host.network.edges)
        named = {tuple(sorted(edge)): i for i, edge in enumerate(ports)}
        zero_bits = [graph.fixed[a] >> b & 1 for a, b in edges]
        original = tuple(host.printed_permissions(zero_bits))
        representatives = {}
        for site, field in enumerate(host.fields, 1):
            if 0 < field < len(host.slot_labels):
                raw = host.slot_labels[field]
                if 1 <= raw <= side:
                    representatives.setdefault(raw - 1, site)
        assert len(representatives) == side
        for word in range(1 << len(tables.entries)):
            adjacency = graph.graph(word)
            bits = [adjacency[a] >> b & 1 for a, b in edges]
            pins = tuple(host.printed_permissions(bits))
            for j, (a, b) in enumerate(edges):
                address = named.get((a, b))
                value = (word >> address & 1) if address is not None else zero_bits[j]
                # The last clause in each eight-clause group queries exactly one sign.
                assert value == bits[j] == (pins[8*j + 7][1] < 0)
                assert pins[8*j:8*j + 7] == original[8*j:8*j + 7]
                for target in (0, 1):
                    out = target ^ int(pins[8*j + 7][1] < 0)
                    assert out == target ^ value and out ^ value == target
                    toggle_checks += 1
                literal_bits += 8
            cliques = [set(selected) for selected in combinations(range(side), side//2)
                       if all(adjacency[a] >> b & 1 for a, b in combinations(selected, 2))]
            ans = checks.named_choices(word)
            if ans is None:
                off_domain += bool(cliques)
                assert bool(cliques) == any(tables.singletons(a) & word == tables.singletons(a)
                                            for a in tables.assignments())
                continue
            chosen = graph.witness(ans[0])
            assert cliques == [chosen]
            full = host.lift({v + 1 for v in chosen})
            full.extend([0] * (3 * len(edges)))
            assert old_loss(chain(host.clauses, pins), full) == 0
            recovered = {v for v, site in representatives.items() if full[site]}
            assert recovered == chosen
            inverse = [j for (g, j), v in sorted(graph.option.items()) if v in recovered]
            assert tuple(inverse) == ans[0]
            clauses += len(host.clauses) + len(pins)
            decoded += 1
    assert off_domain
    return decoded, clauses, literal_bits, toggle_checks, off_domain


if __name__ == "__main__":
    print("complete tables, minima, infeasible, feasible supersets, erasures, forced owners",
          exhaustive_tables(), flush=True)
    print("field decisions, owner deletions, primal and dual minimizers, objectives, erasure debits",
          matrix_norms(), flush=True)
    print("signed phase checks, six-trial probabilities, hidden erasure lookups",
          coherent_checks(), flush=True)
    print("full words, scored native clauses, programming rows, reversible toggles, off-promise positives",
          native_words())
