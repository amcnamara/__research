"""Check ternary phases, binary descent, and the exact cost of changing a pair."""

from collections import Counter
from itertools import product
from random import Random

import z3

from check_signed_three_state_phases_through_scrambled_prism_covers import (
    cyclic_triple, proper_five_base, protected_cover,
)
from three_state_phases_from_unordered_signed_sat_prism_clauses import three_state_word


def signs(rows):
    count = Counter(lit for row in rows for lit in row)
    return {abs(lit): int(count[-abs(lit)] > count[abs(lit)]) for lit in count}


def truth(row, word):
    return tuple(word[abs(lit)] ^ (lit < 0) for lit in row)


def phase_space(rows, root):
    """Intersect an affine parametrization with each equation as it arrives."""
    names = sorted({abs(lit) for row in rows for lit in row})
    site = {v: j for j, v in enumerate(names)}
    gauge = signs(rows)
    offset = [0] * len(names)
    directions = [[int(i == j) for j in range(len(names))] for i in range(len(names))]
    equations = [(tuple(site[abs(lit)] for lit in row),
                  sum((lit < 0) ^ gauge[abs(lit)] for lit in row)) for row in rows]
    if root is not None:
        equations.append(((site[root],), 0))
    for scope, rhs in equations:
        coeff = [sum(u[i] for i in scope) % 3 for u in directions]
        debt = (rhs - sum(offset[i] for i in scope)) % 3
        pivot = next((j for j, a in enumerate(coeff) if a), None)
        if pivot is None:
            if debt:
                return None
            continue
        normal = [(x * coeff[pivot]) % 3 for x in directions[pivot]]
        offset = [(x + debt * y) % 3 for x, y in zip(offset, normal, strict=True)]
        directions = [[(x - a * y) % 3 for x, y in zip(u, normal, strict=True)]
                      for j, (a, u) in enumerate(zip(coeff, directions, strict=True)) if j != pivot]
    return dict(zip(names, offset, strict=True)), directions


def table_controls():
    cases = 0
    for phase in product(range(3), repeat=3):
        for sign in product(range(2), repeat=3):
            adjusted = tuple((p - s) % 3 for p, s in zip(phase, sign, strict=True))
            if sum(adjusted) % 3:
                continue
            allowed = {a for a in range(3) if any((p == a) ^ s for p, s in zip(phase, sign, strict=True))}
            if len(set(adjusted)) == 3:
                assert allowed == {0, 1, 2}
            else:
                assert len(set(adjusted)) == 1
                t = adjusted[0]
                assert allowed == ({t} if not any(sign) else {0, 1, 2} - {(t + 1) % 3})
            cases += 1
    traces = []
    for copies in (1, 2, 3, 4):
        rows = []
        for i in range(copies):
            scope = tuple(range(3*i + 1, 3*i + 4))
            rows.extend([scope] * 3 + [tuple(-v for v in scope)] * 2)
        record = {}
        result = three_state_word(rows, record=record, try_ordered=False)
        assert record["free"] == copies and ((result is not None) == (copies <= 3))
        witness = {i + 1: int(i % 3 == 0) for i in range(3*copies)}
        assert all(any(truth(row, witness)) for row in rows)
        if result is not None:
            assert record["trials"] > 1 and all(any(truth(row, result)) for row in rows)
        traces.append(record.get("trials", 0))
    assert cases == 72
    return cases, traces


def exception_price(patterns):
    return min(patterns.count(1 << j) for j in range(3))


def local_prices():
    checked = 0
    perfect_triples = 0
    for sheets in (1, 2, 3):
        for patterns in product(range(8), repeat=sheets):
            direct = [sheets + 1] * (sheets + 1)
            for omitted in product(range(3), repeat=sheets):
                deviations = sheets - max(omitted.count(j) for j in range(3))
                loss = sum((p & ~(1 << j)) == 0 for p, j in zip(patterns, omitted, strict=True))
                for budget in range(deviations, sheets + 1):
                    direct[budget] = min(direct[budget], loss)
            price = exception_price(patterns)
            if sheets == 3 and 0 not in patterns:
                positive_majority = any(sum((p >> j) & 1 for p in patterns) >= 2 for j in range(3))
                assert price == int(not positive_majority)
                perfect_triples += 1
            for budget, loss in enumerate(direct):
                assert loss == patterns.count(0) + max(0, price - budget)
                checked += 1
    assert perfect_triples == 343
    assert exception_price((1, 1, 1, 2, 4)) == 1
    assert exception_price((1, 1, 1, 2, 2, 4, 4)) == 2
    return checked, perfect_triples


def audit_layouts(rows):
    rng = Random(30330406)
    original = sorted(signs(rows))
    for trial in range(65):
        labels = dict(zip(original, rng.sample(original, len(original)), strict=True))
        flips = {v: rng.randrange(2) for v in original}
        received = [tuple(labels[abs(lit)] * (-1 if (lit < 0) ^ flips[abs(lit)] else 1)
                          for lit in rng.sample(row, 3)) for row in rows]
        rng.shuffle(received)
        if trial == 0:
            received = rows
        gauge = signs(received)
        _, full = phase_space(received, None)
        pinned, free = phase_space(received, min(gauge))
        assert len(full) == 1 and not free
        assert all(len({(pinned[abs(lit)] - ((lit < 0) ^ gauge[abs(lit)])) % 3
                        for lit in row}) == 3 for row in received)
        levels = [{v: int(pinned[v] == a) ^ gauge[v] for v in pinned} for a in range(3)]
        assert all(all(any(truth(row, w)) for row in received) for w in levels)
        log = {}
        word = three_state_word(received, record=log, try_ordered=False)
        assert word in levels and log["free"] == 0 and log["trials"] == 1
        if trial == 0:
            original_levels = levels
    return original_levels


def protected_fibers(rows, base):
    # Only the verifier uses the emitter's last renaming to price descent.
    # The solver above received the signed rows alone.
    sites = sorted(signs(rows))
    switched = Random(5251915).sample(sites, len(sites))
    origin = {v: 1 + j // 3 for j, v in enumerate(switched)}
    old_g, new_g = signs(base), signs(rows)
    def signature(row, side, gauge):
        return tuple(sorted((side[abs(lit)], (lit < 0) ^ gauge[abs(lit)]) for lit in row))
    base_keys = [signature(row, {v: v for v in old_g}, old_g) for row in base]
    assert len(set(base_keys)) == len(base)
    groups = [[] for _ in base]
    for row in rows:
        r = base_keys.index(signature(row, origin, new_g))
        by_port = {origin[abs(lit)]: lit for lit in row}
        groups[r].append(tuple(by_port[abs(lit)] for lit in base[r]))
    for group in groups:
        assert len(group) == 3
        assert all(len({abs(row[j]) for row in group}) == 3 for j in range(3))
    return groups, origin


def prices_for_word(groups, word):
    terms = [tuple(sum(int(t) << j for j, t in enumerate(truth(row, word))) for row in group)
             for group in groups]
    return sum(term.count(0) for term in terms), sum(map(exception_price, terms))


def base_majority(word, sites, base_gauge, cover_gauge):
    return {old: int(sum(word[v] ^ cover_gauge[v] for v in word if sites[v] == old) >= 2)
            ^ base_gauge[old] for old in base_gauge}


def kernel_controls(base):
    rng = Random(18783033)
    unsigned = [tuple(map(abs, row)) for row in base]
    _, base_kernel = phase_space(unsigned, None)
    assert len(base_kernel) == 1
    dims = Counter()
    for sample in range(60):
        lifted = []
        for row in unsigned:
            shifts = [rng.randrange(3) if sample else 0 for _ in row]
            for h in range(3):
                lifted.append(tuple(3*(v-1) + 1 + (h+j) % 3 for v, j in zip(row, shifts, strict=True)))
        _, kernel = phase_space(lifted, None)
        assert len(kernel) <= 3 * len(base_kernel)
        if sample == 0:
            assert len(kernel) == 3
        dims[len(kernel)] += 1
    return dict(dims)


def least_exceptions(groups):
    bits = {abs(lit): z3.Bool(f"x{abs(lit)}") for group in groups for row in group for lit in row}
    solver = z3.Solver()
    prices = []
    for group in groups:
        terms = [[bits[abs(lit)] if lit > 0 else z3.Not(bits[-lit]) for lit in row] for row in group]
        solver.add(*[z3.Or(row) for row in terms])
        singles = [z3.Or([z3.And([lit if p == j else z3.Not(lit) for p, lit in enumerate(row)])
                          for row in terms]) for j in range(3)]
        prices.append(z3.And(singles))
    for budget in range(len(groups) + 1):
        solver.push()
        solver.add(z3.PbLe([(p, 1) for p in prices], budget))
        state = solver.check()
        if state == z3.sat:
            model = solver.model()
            word = {v: int(z3.is_true(model.eval(x, model_completion=True))) for v, x in bits.items()}
            assert prices_for_word(groups, word) == (0, budget)
            return budget, word
        assert state == z3.unsat
        solver.pop()
    raise AssertionError("no satisfying lift")


def main():
    cases, trials = table_controls()
    print("zero-sum local cases", cases, "accepted trial numbers and out-of-budget miss", trials)
    print("pair prices and three-sheet majority identities", local_prices())
    base, received = proper_five_base(), protected_cover(1)
    assert len(received) == len(cyclic_triple(base)) == 45
    base_losses = []
    for bits in product(range(2), repeat=9):
        word = dict(enumerate(bits, 1))
        base_losses.append(sum(not any(truth(row, word)) for row in base))
    assert min(base_losses) == 1
    levels = audit_layouts(received)
    groups, origin = protected_fibers(received, base)
    original_g, gauge = signs(base), signs(received)
    for word in levels:
        assert all(sum(word[v] ^ gauge[v] for v in word if origin[v] == old) == 1 for old in original_g)
        assert prices_for_word(groups, word) == (0, 3)
    assert sum(not any(truth(row, original_g)) for row in base) == 3
    best, word = least_exceptions(groups)
    assert best == 1
    printed_witness = {v: (0x608000 >> (v-1)) & 1 for v in origin}
    for assignment in (printed_witness, word):
        assert prices_for_word(groups, assignment) == (0, 1)
        descended = base_majority(assignment, origin, original_g, gauge)
        assert sum(not any(truth(row, descended)) for row in base) == 1
    print("base nullity one, cyclic cover nullities", kernel_controls(base))
    print("65 ordered and switched inputs, unique pinned phase, three verified readouts each", flush=True)
    print("base minimizers", base_losses.count(1), "single-exception perfect lift", hex(0x608000),
          "rainbow readout exceptions", [prices_for_word(groups, w)[1] for w in levels])


if __name__ == "__main__":
    main()
