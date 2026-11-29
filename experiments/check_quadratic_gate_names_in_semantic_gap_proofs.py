"""Quadratic naming, binary semantic inference and elimination on exact cylinder fibers."""

from collections import Counter
from itertools import permutations, product

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, gate_image, multiply, raw_names,
    row_failure, truth_coefficients, value,
)


def compile_guards(rows):
    raw = max(abs(l) for row in rows for l in row)
    gates = []
    addresses = {}
    uses = []
    for row in rows:
        pair = tuple(sorted(row[:2], key=abs))
        if pair not in addresses:
            table = 1 << sum(int(l < 0) << j for j, l in enumerate(pair))
            addresses[pair] = raw+len(gates)
            gates.append((tuple(abs(l)-1 for l in pair), table))
        uses.append(addresses[pair])
    names = raw_names(raw+len(gates))
    axioms = [row_failure(names, row, 2) for row in rows]
    equations = []
    for j, (parents, table) in enumerate(gates, raw):
        failures = [row_failure(names, row, 2) for row in defining_rows(parents, table, j)]
        equation = {}
        for f in failures:
            equation = add(equation, f, 2)
        assert max(m.bit_count() for m in equation) == 2
        equations.append(equation)
        axioms.extend(failures)
    for i, row in enumerate(rows):
        gamma = row_failure(names, (row[2],), 2)
        obligation = multiply(names[uses[i]], gamma, 2)
        assert obligation == add(axioms[i], multiply(gamma, equations[uses[i]-raw], 2), 2)
        equations.append(obligation)
    return raw, gates, axioms, equations


def local_identities():
    stats = Counter()
    for order in permutations((1, 2, 3)):
        for signs in product((-1, 1), repeat=3):
            row = tuple(i*s for i, s in zip(order, signs))
            q, gates, axioms, obligations = compile_guards([row])
            for full in range(1 << (q+len(gates))):
                failures = [value(f, full, 2) for f in axioms]
                gate, residual = [value(f, full, 2) for f in obligations]
                assert gate == sum(failures[1:]) % 2
                assert gate or failures[0] or not residual
                assert (not any(failures)) == (not gate and not residual)
                stats["gate and clause inference assignments"] += 1
    return stats


def prefix_terms(axioms, equations, full):
    flags = [value(f, full, 2) for f in equations]
    terms = [1, *(value(f, full, 2) for f in axioms), *flags]
    passing = 1
    for failure in flags:
        passing *= 1-failure
        terms.append(passing)
    return terms


def localized_proofs():
    complete = [tuple((i+1)*(-1 if w >> i & 1 else 1) for i in range(3)) for w in range(8)]
    fixtures = [complete, complete[1:],
                [(1, 2, 3), (2, 1, -4), (-2, 3, -4), (2, 1, 4)]]
    stats = Counter()
    for rows in fixtures:
        q, gates, axioms, eqs = compile_guards(rows)
        completion, excess = compose(raw_names(q), gates, 2, 2)
        assert excess is None
        sites = sorted({j for parents, _ in gates for j in parents})
        truth = literal_masks(rows)
        full_count = 1 << (q+len(gates))
        terms = [prefix_terms(axioms, eqs, w) for w in range(full_count)]
        columns = set()
        for column in zip(*terms):
            columns.add(sum(bit << j for j, bit in enumerate(column)))
        columns.discard(0)
        old_universe = (1 << (1 << q))-1
        summed = 0
        localized = set()
        terminal_failures = 0
        for alpha in range(1 << len(sites)):
            base = sum((alpha >> j & 1) << site for j, site in enumerate(sites))
            site_mask = sum(1 << site for site in sites)
            named = evaluate_gates([base >> j & 1 for j in range(q)], gates)
            ext = sum(v << i for i, v in enumerate(named[q:], q))
            interval = 0
            images = [0]*len(terms[0])
            for x in range(1 << q):
                inside = int(x & site_mask == base)
                interval |= inside << x
                full = x | ext
                for j, val in enumerate(terms[full]):
                    images[j] |= (inside*val) << x
                for f in axioms[len(rows):]:
                    assert inside*value(f, full, 2) == 0
                if inside:
                    assert [value(f, x, 2) for f in completion] == [
                        full >> j & 1 for j in range(q+len(gates))]
                    assert terms[full][-1] == (loss(truth, x) == 0)
                    terminal_failures += terms[full][-1]
                stats["localized proof evaluations"] += 1
            summed ^= interval
            localized.update(images)
            stats["coordinate partitions"] += 1
        assert summed == old_universe
        assert terminal_failures == sum(loss(truth, x) == 0 for x in range(1 << q))
        if rows == complete:
            assert not terminal_failures
        else:
            assert terminal_failures
        localized.discard(0)
        assert len(localized) <= (1 << len(sites))*len(columns)
        stats["distinct nonzero terms after localizing"] += len(localized)
        stats["complete named assignments"] += full_count
        stats["reused pair names"] += len(rows)-len(gates)
    return stats


def quadratic_transcripts():
    stats = Counter()
    for table in range(16):
        quadratic = sum(((w & 3 == 3) ^ (w & 12 == 12)) << w for w in range(16))
        gates = [((0, 1), 6), ((2, 3), 6), ((4, 5), table),
                 ((6, 0), 6), ((7, 1, 2, 3), quadratic), ((8, 6), 6)]
        rows = [row for j, (parents, fn) in enumerate(gates, 4)
                for row in defining_rows(parents, fn, j)]
        nonaffine = [i for i, (parents, fn) in enumerate(gates)
                     if any(c and m.bit_count() > 1 for m, c in
                            enumerate(truth_coefficients(len(parents), fn, 2)))]
        counts = [0]*16
        for transcript in product((0, 1), repeat=len(nonaffine)):
            assigned = dict(zip(nonaffine, transcript))
            images = raw_names(4)
            cell = {0: 1}
            for j, (parents, fn) in enumerate(gates):
                poly = gate_image([images[i] for i in parents], fn, 2)
                if j in assigned:
                    assert all(m.bit_count() <= 2 for m in poly)
                    cell = multiply(cell, add(poly, {0: 1-assigned[j]}, 2), 2)
                    images.append({0: 1} if assigned[j] else {})
                else:
                    assert all(m.bit_count() <= 1 for m in poly)
                    images.append(poly)
            for row in rows:
                assert not multiply(cell, row_failure(images, row, 2), 2)
                stats["guarded literal row polynomials"] += 1
            for x in range(16):
                bits = [x >> j & 1 for j in range(4)]
                true = evaluate_gates(bits, gates)
                expected = tuple(true[4+j] for j in nonaffine) == transcript
                assert value(cell, x, 2) == expected
                if expected:
                    assert [value(f, x, 2) for f in images] == true
                counts[x] += expected
                stats["nonlinear transcript words"] += 1
        assert counts == [1]*16
    return stats


if __name__ == "__main__":
    print("Actual truth-table gate sums and residual obligations", local_identities())
    print("Elimination and reconstruction on every starting word", localized_proofs())
    print("Quadratic transcript restrictions with shared affine names", quadratic_transcripts())
