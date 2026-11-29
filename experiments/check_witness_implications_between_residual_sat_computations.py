"""Check two actual residual SAT decisions, guarded proofs, and their weighted projections."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from composed_degree_of_shared_boolean_gates import (
    add, defining_rows, evaluate_gates, multiply, native_images, raw_names, row_failure,
)
from degree_lifting_across_witness_observations import observation_cells
from witness_implications_between_residual_sat_computations import (
    ClauseChecker, elimination_proof, enumeration_on_fixed_sites, ordered, prove_verifier_to_residual,
)


def passes(clause, word):
    return any(word >> (abs(l)-1) & 1 == int(l > 0) for l in clause)


def fixtures():
    corners = [tuple(s*(i+1) for i, s in enumerate(signs)) for signs in product((-1, 1), repeat=3)]
    exterior = [(1, 4, 5), (-2, 4, 6), (3, 5, 6)]
    return [corners*2+exterior, corners[:-1]+exterior]


def eliminated_certificates(proof, n, prime, stats):
    raw = raw_names(n)
    failures = [row_failure(raw, node.clause, prime) for node in proof.steps]
    for j, step in enumerate(proof.steps):
        if step.rule == "input":
            continue
        assert step.rule == "resolution"
        products = []
        for parent in step.parents:
            extra = step.clause-proof.steps[parent].clause
            assert {abs(l) for l in extra}.isdisjoint(map(abs, proof.steps[parent].clause))
            assert len(extra)+len(proof.steps[parent].clause) == 1+len(step.clause)
            products.append(multiply(failures[parent], row_failure(raw, extra, prime), prime))
        assert add(*products, prime) == failures[j]
        stats["ordinary PC resolvent identities"] += 1


def decision_semantics():
    stats = Counter()
    rng = Random(71201)
    n = 6
    sources = fixtures()+[[tuple(v*rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), 3))
                            for _ in range(15)] for _ in range(4)]
    for source in sources:
        satisfying = [x for x in range(1 << n) if all(passes(row, x) for row in source)]
        for order in ((), (1,), (1, 6), (6, 1, 5, 2), tuple(range(1, n+1))):
            proof, final = elimination_proof(source, order)
            residual = [proof.steps[j].clause for j in final]
            check = ClauseChecker.print(residual, n)
            kept = [j for j in range(n) if j+1 not in order]
            masked = sum(1 << j for j in kept)
            for prime in (2, 3, 5):
                eliminated_certificates(proof, n, prime, stats)
            for fixed in (kept[:1], kept[::2]):
                prefix = sum(1 << j for j in fixed)
                gates, last = enumeration_on_fixed_sites(source, n, fixed)
                assert all(parent in fixed or parent >= n for parents, _ in gates for parent in parents)
                seen_traces = {}
                for x in range(1 << n):
                    bits = [x >> j & 1 for j in range(n)]
                    actual = check.values({j+1: b for j, b in enumerate(bits)})
                    assert all(any(actual[abs(l)] == int(l > 0) for l in row) for row in check.rows)
                    near = actual[check.output]
                    far_trace = evaluate_gates(bits, gates)
                    far = far_trace[last]
                    assert near == any((x ^ y) & masked == 0 for y in satisfying)
                    assert far == any((x ^ y) & prefix == 0 for y in satisfying)
                    assert near <= far
                    key = x & prefix
                    trace = tuple(far_trace[n:])
                    if key in seen_traces:
                        assert seen_traces[key] == trace
                    else:
                        seen_traces[key] = trace
                    stats["actual two-decision word checks"] += 1
                if not satisfying and fixed:
                    assert len(set(seen_traces.values())) > 1
                    stats["rejecting traces with genuinely varying internal gates"] += 1
    assert not any(all(passes(c, x) for c in fixtures()[0]) for x in range(64))
    assert min(sum(not passes(c, x) for c in fixtures()[0]) for x in range(64))*32 >= 3*len(fixtures()[0])
    assert any(all(passes(c, x) for c in fixtures()[1]) for x in range(64))
    return stats


def replay_definition_only_proofs():
    stats = Counter()
    for source, mode, order in product(fixtures(), ("raw", "bare", "decorated"), ((), (1, 6), (6, 1, 5))):
        if mode == "raw":
            count, blocks = 6, None
        else:
            _, count, blocks = print_native(source, mode == "decorated")
        proof, root, verifier, residual = prove_verifier_to_residual(source, count, blocks,
                                                                    mode == "decorated", order)
        assert proof.steps[root].clause == {-verifier.output, residual.output}
        assert proof.inputs == set(map(frozenset, verifier.rows+residual.rows))
        for i, node in enumerate(proof.steps):
            assert all(parent < i for parent in node.parents)
            if node.rule == "input":
                assert node.clause in proof.inputs and not node.parents
            elif node.rule == "weakening":
                assert proof.steps[node.parents[0]].clause <= node.clause
            else:
                assert node.rule == "resolution"
                first, second = (proof.steps[j].clause for j in node.parents)
                assert node.pivot in first and -node.pivot in second
                assert node.clause == (first-{node.pivot}) | (second-{-node.pivot})
                stats["replayed ordinary resolutions"] += 1
        stats["definition-only witness implications"] += 1
        stats["nodes used by final implications"] += len(proof.trace(root))
    return stats


def weighted_decisions():
    stats = Counter()
    source = fixtures()[0]
    n = 6
    order, fixed = (1, 6), (1, 3)
    assert not set(order) & {i+1 for i in fixed}
    assert all(len({abs(l) for l in row} & set(order)) <= 1 for row in source)
    proof, final = elimination_proof(source, order)
    residual = [ordered(proof.steps[j].clause) for j in final]
    assert max(map(len, residual)) == 4
    gates, last = enumeration_on_fixed_sites(source, n, fixed)
    answers = [tuple(x >> j & 1 for j in fixed) for x in range(1 << n)]
    for mode, anchor, p in product(range(2), range(2), (2, 3, 5)):
        old = native_images(source, mode, anchor, p)
        _, _, blocks = print_native(source, mode)
        stride = 7 if mode else 5
        assert [tuple(block[j*stride][2] for j in range(3)) for block in blocks] == source
        near = ClauseChecker.print(residual, len(old))
        defined = [*old]+[{0: 1}]*(near.output-len(old))
        targets = [row_failure(raw_names(n), c, p) for c in residual if c]
        assert [f for row in near.rows if (f := row_failure(defined, row, p))] == targets
        for _, (words, indicator) in observation_cells(n, answers, p).items():
            trace = evaluate_gates([words[0] >> j & 1 for j in range(n)], gates)
            assert trace[last] == 0
            images = defined+[({0: 1} if bit else {}) for bit in trace[n:]]
            assert images[near.output-1] == {0: 1}
            assert images[near.output+last-n] == {}
            for j, (parents, table) in enumerate(gates):
                physical = [i if i < n else near.output+i-n for i in parents]
                for row in defining_rows(physical, table, near.output+j):
                    failure = row_failure(images, row, p)
                    assert not multiply(indicator, failure, p)
                    stats["far computation rows before weighting that can fail"] += bool(failure)
                    stats["weighted far computation rows"] += 1
            for row in near.rows:
                f = row_failure(images, row, p)
                assert not f or f in targets
                stats["near residual decision rows"] += 1
            for c, block in zip(source, blocks):
                target = multiply(indicator, row_failure(raw_names(n), c, p), p)
                failures = [w for row in block if (w := multiply(indicator, row_failure(old, row, p), p))]
                assert failures == ([target] if target else [])
                stats["weighted literal native rows"] += len(block)
            stats["opposite provisional decision outputs"] += 1
    assert stats["far computation rows before weighting that can fail"]
    return stats


def extensive_internal_observations():
    stats = Counter()
    n = 400
    source = [tuple(signs[j]*((i+j) % n+1) for j in range(3)) for i in range(n)
              for signs in product((-1, 1), repeat=3)]
    occurrence = 24
    take = n//(4*(1+2*occurrence))
    free = tuple(1+6*i for i in range(take))
    assert len(free) == 2 and all(len(set(free) & set(map(abs, c))) <= 1 for c in source)
    proof, final = elimination_proof(source, free)
    residual = ClauseChecker.print([proof.steps[i].clause for i in final], n)
    assert max(map(len, residual.clauses)) <= 4
    touched = {abs(l) for c in source if set(free) & set(map(abs, c)) for l in c}
    untouched = {frozenset(c) for c in source if not set(free) & set(map(abs, c))}
    assert len(touched) <= (1+2*occurrence)*take
    assert untouched.issubset(map(frozenset, residual.clauses))
    assert not set(free) & {abs(l) for c in residual.clauses for l in c}
    assert len({abs(l) for c in untouched for l in c}) >= 3*n//4
    selected, used = [], set()
    for clause, flag in zip(residual.clauses, residual.flags):
        if frozenset(clause) in untouched and used.isdisjoint(map(abs, clause)):
            selected.append((clause, flag))
            used.update(map(abs, clause))
    assert len(selected)*12*occurrence >= n
    for requested in range(256):
        x = {i: 0 for i in range(1, n+1)}
        for j, (clause, _) in enumerate(selected[:8]):
            for l in clause:
                x[abs(l)] = int(l < 0)
            if requested >> j & 1:
                x[abs(clause[0])] ^= 1
        values = residual.values(x)
        assert not values[residual.output]
        actual = sum(values[f] << j for j, (_, f) in enumerate(selected[:8]))
        assert actual == requested
        stats["distinct full traces with the same negative decision"] += 1
    delta = 49154
    used_per_original = Fraction(3*8160, delta)
    assert used_per_original > Fraction(1, 3)
    assert used_per_original/(12*delta) > Fraction(1, 2**21) > Fraction(3, 8*2**168)
    stats["disjoint independently settable clause flags"] = len(selected)
    return stats


if __name__ == "__main__":
    for test in (decision_semantics, replay_definition_only_proofs, weighted_decisions, extensive_internal_observations):
        result = test()
        print(", ".join(f"{count:,} {name}" for name, count in result.items()), flush=True)
