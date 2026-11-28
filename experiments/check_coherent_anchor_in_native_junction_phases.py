"""Tests of microscopic phase propagation, interference, and a sharp native echo."""

from fractions import Fraction as F
from itertools import product
from random import Random

import numpy as np

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from coherent_anchor_in_native_junction_phases import (
    conditional_loss_table, full_clause_circuit, literal_loss_table, normalized,
    path_circuit, quarter_phase, source_histogram, uniform_state, x_mix,
)
from girth_in_the_truth_heat_bath_barrier import ball
from local_seeds_on_ordinary_source_covers import incidence, signed_double_covers, sparse_scopes


def microscopic_checks():
    clause = (-1, 2, -3)
    comparisons = atoms = 0
    examples = []
    for decorated in (False, True):
        costs, anchor, n = literal_loss_table(clause, decorated)
        tables = [conditional_loss_table(clause, decorated, a) for a in range(2)]
        for a, conditioned in enumerate(tables):
            direct = costs.reshape(-1, 2, 1 << anchor)[:, a, :].ravel()
            assert np.array_equal(conditioned, direct)
            comparisons += len(direct)
        trials = []
        for angles in ((1,), (2,), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (1, 3)):
            full = full_clause_circuit(costs, n, angles)
            paths, dephased, fixed = path_circuit(tables, angles)
            assert full == paths
            factor = 1 << (len(angles)-1)
            assert all(p <= factor*q for p, q in zip(full, dephased))
            for j, q in enumerate(dephased):
                assert q == sum(h[j] for h in fixed) / len(fixed)
            tv = sum(abs(p-q) for p, q in zip(full, dephased))/2
            if len(angles) == 1:
                assert not tv
            trials.append((tv, angles, full[5], dephased[5]))
            atoms += len(full)
        best = max(trials)
        assert best[0] > 0
        examples.append(best)
    return comparisons, atoms, examples


def pinned_path_costs(length, active, decorated):
    """Evaluate the published literal printer on every active source and anchor word."""
    source = [(j+1, length+j+1, length+j+2) for j in range(length)]
    anchor, last, blocks = print_native(source, decorated)
    pinned = 0
    cursor = anchor
    for _ in source:
        for _ in range(3):
            pinned |= 1 << (cursor+1) | 1 << (cursor+2)  # r=z=1; new vertex is zero.
            cursor += 3
            if decorated:
                pinned |= 1 << cursor
                cursor += 1
        cursor += 1  # zero pad
    assert cursor == last
    masks = [literal_masks(rows) for rows in blocks]
    number = len(active)
    costs = np.zeros((length, 1 << (number+1)), dtype=np.int64)
    for x in range(1 << number):
        chosen = sum(((x >> i) & 1) << j for i, j in enumerate(active))
        for a in (0, 1):
            word = pinned | chosen | (a << (anchor-1))
            column = x + (a << number)
            costs[:, column] = [loss(lines, word) for lines in masks]
            assert all(costs[j, column] == 1-a*((chosen >> j) & 1) for j in range(length))
    return costs, sum(map(len, masks)) * (1 << (number+1))


def echo_laws(phases, number, rotated):
    """Direct ancilla-unitary evolution and all individually normalized fixed paths."""
    count = 1 << number
    state = uniform_state(2*count)
    for j, table in enumerate(phases):
        state = quarter_phase(state, table)
        if j+1 < len(phases):
            state = x_mix(state, [number])
    coherent = normalized(source_histogram(x_mix(state, rotated), number))
    fixed = []
    for path in product(range(2), repeat=len(phases)):
        word = uniform_state(count)
        for table, a in zip(phases, path):
            word = quarter_phase(word, table[a*count:(a+1)*count])
        fixed.append(normalized(source_histogram(x_mix(word, rotated), number)))
    return coherent, fixed


def echo_controls():
    native_rows = path_count = 0
    for decorated in (False, True):
        for length in (2, 7, 16, 41):
            costs, number = pinned_path_costs(length, (0, length-1), decorated)
            native_rows += number
            all_rows = 2*costs.sum(axis=0)
            actual, fixed = echo_laws([all_rows, all_rows], 2, [0])
            assert actual == (F(1, 2), 0, 0, F(1, 2))
            assert all(h == (F(1, 4),)*4 for h in fixed)
            path_count += len(fixed)
        for pairs in range(1, 6):
            active = list(range(2*pairs))
            costs, number = pinned_path_costs(len(active), active, decorated)
            native_rows += number
            controls = [2*(costs[i]+costs[i+pairs]) for i in range(pairs)]
            phases = [controls[0]] + [a+b for a, b in zip(controls, controls[1:])] + [controls[-1]]
            actual, fixed = echo_laws(phases, len(active), range(pairs))
            equal = [x for x in range(len(actual)) if x >> pairs == x % (1 << pairs)]
            assert sum(actual[x] for x in equal) == 1
            assert all(actual[x] == F(1, 1 << pairs) for x in equal)
            assert all(sum(h[x] for x in equal) == F(1, 1 << pairs) for h in fixed)
            path_count += len(fixed)
    return native_rows, path_count


def local_supports():
    rng = Random(77291)
    scopes = sparse_scopes(63, 3, 3)
    signed = [tuple(v if rng.randrange(2) else -v for v in row) for row in scopes]
    _, yes, no, _ = signed_double_covers(signed)
    bounds = row_count = 0
    for rows, decorated in product((yes, no), (False, True)):
        n, graph = incidence(rows)
        anchor, last, blocks = print_native(rows, decorated)
        width = 13 if decorated else 10
        assert last == anchor + width*len(rows)

        def site(name):
            return name if name < anchor else n+1+(name-anchor-1)//width

        live = [[], []]
        for f, block in enumerate(blocks, n+1):
            for row in block:
                row_count += 1
                remaining = {abs(v) for v in row if abs(v) != anchor}
                grouped = {site(v) for v in remaining}
                assert f in grouped and len(grouped) <= 2 and grouped <= {f, *graph[f]}
                for a in (0, 1):
                    if not any(abs(v) == anchor and a == (v > 0) for v in row):
                        live[a].append(remaining)
        for root in rng.sample(range(1, n+1), 6):
            for path in product(range(2), repeat=3):
                raw = {root}
                for radius, a in enumerate(reversed(path), 1):
                    add = set()
                    for gate in live[a]:
                        if gate & raw:
                            add.update(gate)
                    raw.update(add)
                    reached = {site(v) for v in raw}
                    assert reached <= ball(graph, root, radius)
                    bounds += 1
    return row_count, bounds


def main():
    costs, atoms, examples = microscopic_checks()
    print("pinned loss entries and exact unrestricted source atoms", costs, atoms, flush=True)
    print("maximum TV examples (quarter turns, coherent/dephased false-clause probabilities)")
    for tv, angles, actual, dephased in examples:
        print(tv, angles, actual, dephased, flush=True)
    print("pinned literal rows and echo histories", *echo_controls(), flush=True)
    print("literal supports and frozen-history cone comparisons", *local_supports(), flush=True)


if __name__ == "__main__":
    main()
