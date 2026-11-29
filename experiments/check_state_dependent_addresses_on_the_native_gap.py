"""Two different addresses, dense shared biases, exact rank tails and projected gate rows."""

from collections import Counter
from fractions import Fraction
from itertools import product

from affine_clause_projections import parity, rank
from check_sat_loss_at_five_row_junctions import print_native
from check_separated_coefficients_on_native_gap_sources import incidence
from composed_degree_of_shared_boolean_gates import (
    add, compose, defining_rows, evaluate_gates, multiply, raw_names, row_failure, value,
)
from hard_restrictions_on_native_conjunction_chains import restrict_poly, signal_support
from satisfying_forest_pins_for_sparse_native_parities import local_models, native_atoms, native_parity
from state_dependent_addresses_on_sparse_affine_continuations import (
    compile_addressed_states, decode, grouped_state, normalize_form, xor_forms,
)


def degree(poly):
    return max((mask.bit_count() for mask in poly), default=0)


def program(q, old, names, rich):
    local = next((i for i, (mask, _) in enumerate(names) if mask >> q), 1)
    dense = sum(1 << j for j in range(q)) | (1 << local)
    muxes = []
    pairs = [(0, local), (2, 1), (local, 2), (3, 0), (q-1, 3), (1, local)]
    for i in range(19):
        a, b = pairs[i % len(pairs)]
        zero, one = (1 << a, i % 2), (1 << b, (i//2) % 2)
        if rich and i % 3:
            diff = (zero[0] ^ one[0] ^ (1 << ((i+2) % q)), i & 1)
            zero = (dense, i//2 & 1)
            one = xor_forms(zero, diff)
        elif i in (5, 11):
            one = xor_forms(zero, (0, 1))
        if i == 17:
            zero, one = (1 << (old-1), 1), (1 << (old-1), 1)
        parent = None if not i else 3 if i == 10 else i-1
        muxes.append((parent, zero, one))
    return muxes


def true_state_programs():
    stats = Counter()
    rows = [(1, -2, 3), (-3, 4, -5), (5, 6, 1)]
    for mode, anchor, rich, start in product(("raw", "bare", "decorated"), range(2), range(2), range(2)):
        initial, atoms, names = native_atoms(rows, mode, anchor)
        instructions = program(6, len(initial), names, rich)
        gates, state_ids, forms = compile_addressed_states(len(initial), instructions, start)
        k = max(normalize_form(xor_forms(a, b), names)[0].bit_count() for _, a, b in instructions)
        assert k <= (3 if rich else 2)
        for pins in ({}, {2: 1}, {0: 0, 4: 1}):
            signals = [restrict_poly(f, pins, 2) for f in initial]
            images, excess = compose(signals, gates, 2)
            assert excess is None
            data = []
            for i, address in enumerate(state_ids):
                groups, j, sites, trace = grouped_state(instructions, i, names, atoms, pins, start)
                assert len(groups) <= j+1 and sites.bit_count() <= 2*k*j
                assert trace == sorted(trace)
                direct = {}
                for region, bias in groups:
                    assert not signal_support(region) & ~sites
                    assert degree(region) <= 2*j and degree(bias) <= 2
                    direct = add(direct, multiply(region, bias, 2), 2)
                assert degree(direct) <= 2*j+2 and direct == images[address]
                data.append((groups, sites))
                stats["grouped intermediate states"] += 1
            for (mask, offset), address in forms.items():
                m, c = normalize_form((mask, offset), names)
                assert images[address] == restrict_poly(native_parity(m, c, atoms), pins, 2)
                stats["shared affine name substitutions"] += 1
            for child, (parents, table) in enumerate(gates, len(initial)):
                for row in defining_rows(parents, table, child):
                    assert not row_failure(images, row, 2)
                    stats["physical-input and state gate clauses"] += 1
            for x in range(64):
                old_bits = [value(f, x, 2) for f in signals]
                old_word = sum(b << j for j, b in enumerate(old_bits))
                actual = evaluate_gates(old_bits, gates)
                outputs = []
                for i, (parent, zero, one) in enumerate(instructions):
                    incoming = start if parent is None else outputs[parent]
                    mask, offset = one if incoming else zero
                    output = parity(old_word & mask) ^ offset
                    groups, sites = data[i]
                    answers = [value(bias, x, 2) for _, bias in groups]
                    assert actual[state_ids[i]] == output == decode(groups, x & sites, answers)
                    outputs.append(output)
                    stats["literal evaluated state outputs"] += 1
                if mode != "raw":
                    _, _, blocks = print_native(rows, mode == "decorated")
                    for row, block in zip(rows, blocks):
                        assert sum(all((old_word >> (abs(l)-1) & 1) == int(l < 0) for l in clause)
                                   for clause in block) == value(restrict_poly(
                                       row_failure(raw_names(6), row, 2), pins, 2), x, 2)
                        stats["actual old native rows"] += len(block)
    return stats


def exact_rank_tails():
    rows = [(1, -2, 3), (3, 4, -5)]
    q, adj = incidence(rows)
    clusters = [{v} for v in range(q)] + [{c, *adj[c]} for c in range(q, len(adj))]
    clusters.append(set(range(len(adj))))
    theta = Fraction(1, 128)
    selected = theta*(1-theta)**(len(clusters)-1)
    measures = [({}, 1-len(clusters)*selected)]
    for cluster in clusters:
        options = list(local_models(rows, q, cluster))
        measures.extend((pins, selected/len(options)) for pins in options)
    assert sum(weight for _, weight in measures) == 1
    stats = Counter()
    for mode in ("raw", "bare", "decorated"):
        old, atoms, names = native_atoms(rows, mode, 1)
        instructions = program(q, len(old), names, True)
        for i in range(len(instructions)):
            equations = []
            root = i
            while root is not None:
                root, zero, one = instructions[root]
                equations.append(normalize_form(xor_forms(zero, one), names))
            previous, first = 0, {}
            for end in range(1, len(equations)+1):
                d = rank(row for row, _ in equations[:end])
                if d > previous:
                    first[d] = end
                    previous = d
            observed = [Fraction(0) for _ in range(previous+1)]
            reference = list(observed)
            polynomials = [native_parity(mask, offset, atoms) for mask, offset in equations]
            for pins, weight in measures:
                _, j, _, _ = grouped_state(instructions, i, names, atoms, pins)
                bits = [x for x in range(1 << q) if all(x >> v & 1 == b for v, b in pins.items())]
                for d, end in first.items():
                    observed[d] += weight * (j >= d)
                    feasible = any(all(value(f, x, 2) for f in polynomials[:end]) for x in bits)
                    reference[d] += weight*feasible
                    stats["direct pinned rank and feasibility comparisons"] += 1
            assert observed == reference and all(t < 1 for t in observed[1:])
            stats["exact nontrivial rank tail probabilities"] += len(first)
    return stats


def guarded_states():
    n = 4
    old, atoms, names = native_atoms([(1, 2, 3), (1, 3, 4)], "raw", 0)
    dense = ((1 << n)-1, 0)
    instructions = [(None, (1, 0), (2, 1)), (0, dense, xor_forms(dense, (6, 0))),
                    (1, (2, 1), (4, 0)), (0, (8, 0), (8, 0))]
    gates, state_ids, _ = compile_addressed_states(n, instructions, 1)
    queries, high = {}, {}
    for i in range(len(instructions)):
        groups, rank0, mask, _ = grouped_state(instructions, i, names, atoms, {}, 1)
        if rank0 > 1:
            for v in range(n):
                if mask >> v & 1:
                    queries.setdefault(tuple(old[v].items()), len(queries))
            for _, f in groups:
                if signal_support(f):
                    queries.setdefault(tuple(sorted(f.items())), len(queries))
            high[i] = groups, mask
    assert high and len(queries) <= 9
    stats = Counter()
    for answers in product(range(2), repeat=len(queries)):
        constants = {}
        for i, (groups, mask) in high.items():
            sites = sum(answers[queries[tuple(old[v].items())]] << v for v in range(n) if mask >> v & 1)
            biases = [answers[queries[tuple(sorted(f.items()))]] if signal_support(f) else int(bool(f))
                      for _, f in groups]
            constants[state_ids[i]] = decode(groups, sites, biases)
        for x in range(1 << n):
            correct = evaluate_gates([x >> j & 1 for j in range(n)], gates)
            guard = any(answers[i] != value(dict(key), x, 2) for key, i in queries.items())
            projected = [constants.get(j, bit) for j, bit in enumerate(correct)]
            for child, (parents, truth) in enumerate(gates, n):
                for row in defining_rows(parents, truth, child):
                    assert guard or any(projected[abs(l)-1] == int(l > 0) for l in row)
                    stats["guarded rows off the true cell" if guard else "guarded rows on the true cell"] += 1
                    if child in constants and not guard:
                        for retained in set(parents) & (set(state_ids)-constants.keys()):
                            if all((projected[abs(l)-1] ^ (abs(l)-1 == retained)) == int(l < 0) for l in row):
                                stats["false mixed inputs on independent states"] += 1
    assert stats["false mixed inputs on independent states"]
    return stats


if __name__ == "__main__":
    print("Actual programs with state-dependent addresses", true_state_programs())
    print("Exact forest law versus full rank events", exact_rank_tails())
    print("Projected affine and state definitions", guarded_states())
