"""Verify positive lower-character cancellations and forced source parities exactly."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from affine_product_side_search import solve_rows
from equality_sign_queries import rank


def parity(mask):
    return mask.bit_count() % 2


def forms_on(fiber, n):
    origin, basis = fiber
    free = [d for d in basis if d]
    return [(sum(((d >> i) & 1) << j for j, d in enumerate(free)),
             (origin >> i) & 1) for i in range(n)]


def literal_forms(clause, forms):
    return [(forms[abs(v)-1][0], forms[abs(v)-1][1] ^ int(v < 0)) for v in clause]


def lower_columns(clauses, forms):
    columns = []
    for clause in clauses:
        assert len(clause) == len({abs(v) for v in clause}) == 3
        signed = literal_forms(clause, forms)
        terms = Counter()
        for mask, bit in signed:
            terms[mask] += (-1)**bit
        for (mask, bit), (other, flip) in combinations(signed, 2):
            terms[mask ^ other] += (-1)**(bit ^ flip)
        columns.append({h: v for h, v in terms.items() if v})
    return columns


def balances(columns, weights):
    return all(sum(w*c.get(h, 0) for w, c in zip(weights, columns)) == 0
               for h in {h for c in columns for h in c})


def maximal_weights(columns):
    """Full-support and one-sign certificates first; exact rational LP on smaller cores."""
    if not columns or balances(columns, [1]*len(columns)):
        return [1]*len(columns)
    active = list(range(len(columns)))
    while active:
        masks = {h for i in active for h in columns[i]}
        killed = set()
        for h in masks:
            entries = [(i, columns[i][h]) for i in active if h in columns[i]]
            if all(v > 0 for _, v in entries) or all(v < 0 for _, v in entries):
                killed.update(i for i, _ in entries)
        if not killed:
            break
        active = [i for i in active if i not in killed]
    weights = [0]*len(columns)
    if active:
        reduced = [columns[i] for i in active]
        if balances(reduced, [1]*len(active)):
            for i in active:
                weights[i] = 1
        else:
            from sympy.solvers.simplex import linprog
            k = len(active)
            eq = [[c.get(h, 0) for c in reduced] + [0]*k
                  for h in sorted({h for c in reduced for h in c})]
            mat, rhs = [], []
            for i in range(k):
                row = [0]*(2*k)
                row[i], row[k+i] = -1, 1
                mat.append(row)
                rhs.append(0)
                row = [0]*(2*k)
                row[k+i] = 1
                mat.append(row)
                rhs.append(1)
            objective, solution = linprog([0]*k + [-1]*k, mat, rhs, eq, [0]*len(eq))
            for index, value in zip(active, solution):
                weights[index] = Fraction(value)
            assert -objective == sum(w > 0 for w in weights)
    assert min(weights) >= 0 and balances(columns, weights)
    return weights


def false_probability(clause, forms, free_dim):
    equations = literal_forms(clause, forms)
    if solve_rows(equations, free_dim) is None:
        return Fraction(0)
    return Fraction(1, 1 << rank(mask for mask, _ in equations))


def restrict_source(clauses, n):
    residual = list(clauses)
    equations = []
    supports = []
    while residual:
        fiber = solve_rows(equations, n)
        if fiber is None:
            return None, residual, equations, supports
        forms = forms_on(fiber, n)
        weights = maximal_weights(lower_columns(residual, forms))
        support = [i for i, weight in enumerate(weights) if weight > 0]
        if not support:
            break
        supports.append(len(support))
        for i in support:
            clause = residual[i]
            equations.append((sum(1 << (abs(v)-1) for v in clause),
                              1 ^ (sum(v < 0 for v in clause) % 2)))
        residual = [c for c, w in zip(residual, weights) if not w]
    return solve_rows(equations, n), residual, equations, supports


def fiber_mean(clauses, fiber, n):
    forms = forms_on(fiber, n)
    return sum(false_probability(c, forms, sum(bool(d) for d in fiber[1])) for c in clauses)


def finish(clauses, n, equations):
    """Steer the uniform conditional mean down to one verified assignment."""
    equations = list(equations)
    for j in range(n):
        choices = []
        for bit in (0, 1):
            fiber = solve_rows([*equations, (1 << j, bit)], n)
            if fiber is not None:
                choices.append((fiber_mean(clauses, fiber, n), bit))
        equations.append((1 << j, min(choices)[1]))
    return solve_rows(equations, n)[0]


def loss(clauses, word):
    return sum(not any(((word >> (abs(v)-1)) & 1) ^ (v < 0) for v in clause) for clause in clauses)


def rail_gadget(a, b, c, rhs):
    """Base one-indexed site x has rails 2x-1 and 2x."""
    def lit(site, rail, negated):
        return (2*site-1+rail) * (-1 if negated else 1)
    return [(lit(a, i, j ^ 1 ^ rhs), lit(b, j, k), lit(c, k, i))
            for i, j, k in product((0, 1), repeat=3)]


def direct_checks():
    base = rail_gadget(1, 2, 3, 1)
    fiber, remaining, equations, steps = restrict_source(base, 6)
    assert not remaining and steps == [8] and len({tuple(map(abs,c)) for c in base}) == 8
    sats = [x for x in range(64) if loss(base, x) == 0]
    assert len(sats) == 4
    for x in range(64):
        violations = sum(parity(h & x) != b for h, b in equations)
        assert violations == 4*loss(base, x)
    # Multiplicity is real: duplicating one clause needs unequal aggregate
    # weights. The maximal support still includes both copies.
    columns = lower_columns([*base, base[0]], forms_on(solve_rows([], 6), 6))
    weights = maximal_weights(columns)
    assert all(weights) and not balances(columns, [1]*9)
    linear = [(1, 2, 3), (3, -4, 5), (5, 6, -7), (-7, 8, 1)]
    untouched, rest, _, rounds = restrict_source(linear, 8)
    assert len(rest) == 4 and not rounds and untouched[0] == 0
    assert fiber_mean(rest, untouched, 8) == Fraction(1, 2)
    # A parity-forced perfect row disappears; rejected corners of inconsistent
    # local equations have mass zero. Compare every three-site signed corner.
    forms = forms_on(fiber, 6)
    checked = 0
    for sites in combinations(range(1, 7), 3):
        for signs in product((-1, 1), repeat=3):
            c = tuple(a*b for a, b in zip(sites, signs))
            assert false_probability(c, forms, 2) == Fraction(sum(loss([c], x) for x in sats), 4)
            checked += 1
    # Once rail 2 is opposite rail 1, the last four rows form one balanced
    # parity on the restricted cube, although their printed scopes differ.
    cascade = [*base, (1, 7, 8), (-2, -7, -8), (2, 7, -8), (2, -7, 8)]
    final, unresolved, forced, cascade_steps = restrict_source(cascade, 8)
    assert final is not None and not unresolved and cascade_steps == [8, 4]
    assert all((loss(cascade, x) == 0) == all(parity(h & x) == y for h, y in forced)
               for x in range(256))
    residual = [(1, 2, 3), (-3, -5, 6), (2, -4, 5)]
    bound = fiber_mean(residual, fiber, 6)
    word = finish(residual, 6, equations)
    assert loss(base, word) == 0 and loss(residual, word) <= bound
    return len(sats), 64, weights, checked, (bound, loss(residual, word)), cascade_steps


def hadamard_sources():
    side = 16
    c = 2*side+1
    q = 2*c
    summaries = []
    for far in (False, True):
        rhs = {(i, j): (parity(i & j) if far else 0)
               for i in range(side) for j in range(side)}
        source = [clause for (i, j), value in rhs.items()
                  for clause in rail_gadget(1+i, 1+side+j, c, value)]
        assert len(source) == len({tuple(map(abs, cl)) for cl in source}) == 2048
        fiber, rest, _, steps = restrict_source(source, q)
        assert not rest and steps == [2048] and (fiber is None) == far
        # The quadratic bent function is self-dual under the length-16 Walsh transform.
        bent = lambda i: (((i & 1) * ((i >> 1) & 1)) ^ (((i >> 2) & 1) * ((i >> 3) & 1)))
        assert all(sum((-1)**(parity(i & j) ^ bent(i)) for i in range(side))
                   == 4*(-1)**bent(j) for j in range(side))
        assignment = [bent(i) if far else 0 for i in range(side)]*2 + [0]
        expanded = sum((bit ^ j) << (2*i+j) for i, bit in enumerate(assignment) for j in (0, 1))
        bad = sum((assignment[i] ^ assignment[side+j]) != v for (i, j), v in rhs.items())
        assert loss(source, expanded) == 2*bad == (192 if far else 0)
        summaries.append((len(source), q, bad, 2*bad))
    return summaries


if __name__ == "__main__":
    print("One-block assignments, unequal weights, conditional corners and rounding", direct_checks())
    print("Same-scope source rows, bits and attained base and ordinary minima", hadamard_sources())
