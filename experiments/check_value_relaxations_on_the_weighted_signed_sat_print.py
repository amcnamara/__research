"""Check local marginals, literal values and template-dependent structure on signed SAT controls."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native


def submarks(sites, maximum):
    return (subset for size in range(maximum + 1) for subset in combinations(sites, size))


def parity_distribution(sites, equations):
    return tuple(word for word in product((0, 1), repeat=len(sites))
                 if all(sum(word[j] for j, name in enumerate(sites) if name in boundary) % 2 == bit
                        for boundary, bit in equations))


def forest_controls():
    # Consecutive pivots share one clone, and each pivot is used by two ordinary rows.
    rows = ((1, 4, 5), (-1, 6, 7), (2, -7, 8), (2, 9, 10), (-3, -10, 11), (3, 12, 13))
    raw = tuple(range(1, 14))
    level = 4
    short = {}
    forest_cases = 0
    for picked in submarks(range(len(rows)), len(rows)):
        incidence = Counter(abs(x) for i in picked for x in rows[i])
        odd = frozenset(x for x, degree in incidence.items() if degree % 2)
        # In a ternary incidence forest #components = #variables - 2 #clauses.
        components = len(incidence) - 2 * len(picked)
        assert not picked or components > 0 and len(odd) >= len(picked) + 2 * components
        if len(picked) <= level:
            assert odd not in short
            short[odd] = sum(1 + sum(x < 0 for x in rows[i]) for i in picked) % 2
        forest_cases += 1
    laws = {}
    comparisons = 0
    for sites in submarks(raw, level):
        rules = [(boundary, bit) for boundary, bit in short.items() if boundary <= set(sites)]
        support = parity_distribution(sites, rules)
        assert support
        laws[sites] = support
        for j in range(len(sites)):
            kept = sites[:j] + sites[j+1:]
            projected = Counter(word[:j] + word[j+1:] for word in support)
            assert projected.keys() == set(laws[kept])
            assert set(projected.values()) == {len(support) // len(laws[kept])}
            comparisons += 1
    # Four-name equation from the two differently signed rows of the first pivot.
    assert len(laws[4, 5, 6, 7]) == 8 and len(laws[4, 7]) == 4
    assert sum(a != b for a, b in laws[4, 7]) == 2
    print("Short selections, normalized fiber laws, one-site restrictions",
          forest_cases, len(laws), comparisons, flush=True)


def xor_packet(scope, target):
    for corner in product((0, 1), repeat=3):
        if sum(corner) % 2 != target:
            yield tuple(-x if b else x for x, b in zip(scope, corner))


def weighted_or_control():
    names = tuple(range(1, 17))
    scopes = list(combinations(names, 3))
    rhs = Random(13217).getrandbits(len(scopes))
    tiers = [sum(1 << i for i in range(j, len(scopes), 3)) for j in range(3)]
    columns = [sum(1 << i for i, row in enumerate(scopes) if x in row) for x in names]
    err = rhs
    minimum = sum((j + 1) * mask.bit_count() for j, mask in enumerate(tiers))
    best = 0
    for t in range(1 << len(names)):
        if t:
            err ^= columns[(t & -t).bit_length() - 1]
        loss = sum((j + 1) * (err & mask).bit_count() for j, mask in enumerate(tiers))
        if loss < minimum:
            minimum, best = loss, t ^ (t >> 1)
    rows = []
    conditional = {}
    for i, scope in enumerate(scopes):
        b = (rhs >> i) & 1
        values = [bits for bits in product((0, 1), repeat=3) if sum(bits) % 2 == b]
        conditional[scope] = values
        for a, c in combinations(range(3), 2):
            assert sorted((v[a], v[c]) for v in values) == list(product((0, 1), repeat=2))
        rows.extend(tuple(xor_packet(scope, b)) * (1 + i % 3))
    assert (len(rows), minimum, best) == (4476, 456, 18875)
    assert minimum > Fraction(3 * len(rows), 32)
    print("Ordinary assignments, weighted rows, exact minimum, strict cutoff",
          1 << len(names), len(rows), minimum, Fraction(3 * len(rows), 32), flush=True)
    return names, rows, conditional, best


def clause_loss(word, rows):
    return sum(not any(word[abs(lit)] != int(lit < 0) for lit in row) for row in rows)


def native_checks(names, rows, conditional, best, decorated):
    root, last, blocks = print_native(rows, decorated)
    # Each substitution is (raw variable, xor bit); raw variable 0 is constant zero.
    functions = {v: (v, 0) for v in names}
    functions[root] = 0, 0
    chosen = {v: (best >> (v - 1)) & 1 for v in names}
    chosen[root] = 0
    cursor = root
    entries = 0
    for raw_row, block in zip(rows, blocks):
        scope = tuple(abs(lit) for lit in raw_row)
        u = scope[0], int(raw_row[0] < 0)
        inverse_w = scope[2], int(raw_row[2] > 0)
        path = (u, inverse_w, (0, 1))
        extra = ((0, 1), (u[0], 1 ^ u[1]), (0, 0))
        state = 0
        for j, lit in enumerate(raw_row):
            previous = state
            state |= chosen[abs(lit)] ^ (lit < 0)
            functions[cursor + 1], chosen[cursor + 1] = path[j], state
            for off in (2, 3):
                functions[cursor + off], chosen[cursor + off] = (0, 1), 1
            cursor += 3
            if decorated:
                cursor += 1
                functions[cursor], chosen[cursor] = extra[j], previous ^ 1
        cursor += 1
        functions[cursor], chosen[cursor] = (0, 0), 0
        block_names = {abs(x) for row in block for x in row}
        for atom in conditional[scope]:
            raw = dict(zip(scope, atom))
            raw[0] = 0
            local = {name: raw[functions[name][0]] ^ functions[name][1] for name in block_names}
            assert clause_loss(local, block) == 0
            entries += len(block)
    assert cursor == last
    actual = sum(clause_loss(chosen, block) for block in blocks)
    assert actual == 456

    def marginal(native_sites):
        inputs = sorted({functions[v][0] for v in native_sites} - {0})
        support = (conditional[tuple(inputs)] if len(inputs) == 3
                   else list(product((0, 1), repeat=len(inputs))))
        counts = Counter()
        for bits in support:
            old = dict(zip(inputs, bits))
            old[0] = 0
            counts[tuple(old[functions[v][0]] ^ functions[v][1] for v in native_sites)] += 1
        return {x: Fraction(c, len(support)) for x, c in counts.items()}

    rng = Random(1930 + decorated)
    for t in range(512):
        selected = tuple(rng.sample(range(1, last + 1), 3)) if t % 2 else (root, *rng.sample(range(root+1, last+1), 2))
        table = marginal(selected)
        for j in range(3):
            projected = Counter()
            for assignment, probability in table.items():
                projected[assignment[:j]+assignment[j+1:]] += probability
            assert projected == marginal(selected[:j]+selected[j+1:])
    print("Native clauses, local atom/row evaluations, mixed-subset restrictions, exact loss",
          sum(map(len, blocks)), entries, 3 * 512, actual, flush=True)


def weighted_template_control():
    # A uniform one-edge signature on an oriented bipartite graph is equivalent
    # in all target values to one oriented edge carrying its total weight.
    arcs = ((0, 3, 2), (0, 5, 4), (1, 3, 3), (1, 4, 1), (2, 4, 5), (2, 5, 2))
    total = sum(w for _, _, w in arcs)
    count = 0
    for reward in product(range(3), repeat=4):
        value = max(sum(w * reward[2 * word[i] + word[j]] for i, j, w in arcs)
                    for word in product((0, 1), repeat=6))
        assert value == total * max(reward)
        count += 1
    print("Binary target tables for the exact weighted one-edge equivalence", count, flush=True)


if __name__ == "__main__":
    forest_controls()
    data = weighted_or_control()
    for print_kind in (False, True):
        native_checks(*data, print_kind)
    weighted_template_control()
