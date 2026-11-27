"""Independent-coordinate search after lossless local affine closure."""
from collections import Counter, defaultdict
from itertools import combinations, product

from semantic_walsh_rank import parity, solve_equations, span, subsets
from three_hole_augmentations import two_sat


def affine_closure(clauses, n):
    groups = defaultdict(set)
    for scope, bad in clauses:
        groups[scope].add(bad)
    equations = set()
    while True:
        chart = solve_equations(equations, n)
        if chart is None:
            return None
        origin, kernel = chart
        additions = set()
        for scope, forbidden in groups.items():
            rows = {v ^ (origin & scope) for v in span(k & scope for k in kernel)}
            allowed = rows - forbidden
            if not allowed:
                return None
            for mask in subsets(scope):
                values = {parity(mask & a) for a in allowed}
                if len(values) == 1 and any(parity(mask & k) for k in kernel):
                    additions.add((mask, values.pop()))
        if not additions:
            return chart
        equations |= additions


def dual_holes(clauses, chart):
    origin, kernel = chart
    holes = []
    for scope, bad in clauses:
        signs = {}
        for part in subsets(scope):
            ray = sum(parity(part & v) << i for i, v in enumerate(kernel))
            bit = parity(part & (bad ^ origin))
            if ray in signs and signs[ray] != bit:
                break
            signs[ray] = bit
        else:
            del signs[0]
            holes.append(signs)
    return holes


def greedy_basis(holes):
    weights = Counter(ray for hole in holes for ray in hole)
    selected, pivots = [], {}
    for ray in sorted(weights, key=lambda x: (-weights[x], x)):
        row = ray
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
            selected.append(ray)
    return selected


def deficit(holes, basis):
    return sum(len(hole).bit_length() - len(set(hole).intersection(basis)) for hole in holes)


def lift_good_clauses(chart, holes, basis):
    origin, kernel = chart
    binary = []
    for hole in holes:
        use = [(j+1) * (1 if hole[ray] == 0 else -1)
               for j, ray in enumerate(basis) if ray in hole]
        if not hole:
            return None
        if len(use) == len(hole).bit_length():
            assert 1 <= len(use) <= 2
            binary.append((use[0], use[-1]))
    bits = two_sat(len(basis), binary)
    if bits is None:
        return None
    latent, _ = solve_equations([(a, j+1 in bits) for j, a in enumerate(basis)], len(kernel))
    word = origin
    for j, v in enumerate(kernel):
        if latent & (1 << j):
            word ^= v
    return word


def local_cost(clauses, word):
    return sum(word & scope == bad for scope, bad in clauses)


def term(sites, row):
    return sum(1 << j for j in sites), sum(1 << j for j, b in zip(sites, row) if b)


def xor_packet(sites, wanted):
    return [term(sites, row) for row in product(range(2), repeat=3) if sum(row) % 2 != wanted]


def binary_packet(u, v, private, bu, bv):
    sites = (u, v, private)
    return xor_packet(sites, 0) + [term(sites, (bu, bv, bu ^ bv))]


def verify_binary():
    cases = 0
    edges = [(0, 1), (1, 2), (2, 0)]
    instances = [[(*e, b >> 1, b & 1) for e, b in zip(edges, signs)]
                 for signs in product(range(4), repeat=3)]
    instances.append([(0, 1, a, b) for a, b in product(range(2), repeat=2)])
    for rows in instances:
        base = [term((u, v), (a, b)) for u, v, a, b in rows]
        clauses = []
        for j, (u, v, a, b) in enumerate(rows):
            clauses.extend(binary_packet(u, v, 3+j, a, b))
        chart = affine_closure(clauses, 3+len(rows))
        assert len(chart[1]) == 3
        holes = dual_holes(clauses, chart)
        basis = greedy_basis(holes)
        assert len(holes) == len(rows) and deficit(holes, basis) == 0
        word = lift_good_clauses(chart, holes, basis)
        assert (word is None) == all(local_cost(base, x) > 0 for x in range(8))
        if word is not None:
            assert local_cost(clauses, word) == 0
        odd_rows = [(scope, 1 ^ parity(bad)) for scope, bad in clauses]
        assert solve_equations(odd_rows, 3+len(rows)) is None
        cases += 1
    return cases


def selector_block(sites, bad, private):
    selectors, outs = range(private, private+3), range(private+3, private+6)
    clauses = xor_packet(selectors, 1)
    for v, s, p in zip(sites, selectors, outs):
        clauses.extend(binary_packet(v, s, p, (bad >> v) & 1, 1))
    return clauses


def verify_hard():
    comparisons = cover_checks = 0
    for bad in range(8):
        clauses = selector_block((0, 1, 2), bad, 3)
        for x in range(8):
            assert min(local_cost(clauses, x | (y << 3)) for y in range(64)) == (x == bad)
            comparisons += 1
        chart = affine_closure(clauses, 9)
        holes = dual_holes(clauses, chart)
        basis = greedy_basis(holes)
        assert len(chart[1]) == len(basis) == 5 and deficit(holes, basis) == 1
        rays = sorted(set.union(*(set(h) for h in holes)))
        best = len(rays)
        for k in range(len(rays) + 1):
            for selected in combinations(rays, k):
                valid = all(len(set(selected).intersection(h)) >= 2 for h in holes)
                if valid:
                    best = min(best, k)
                if k == 5 and len(span(selected)) == 32:
                    assert deficit(holes, selected) >= 1
                cover_checks += 1
        assert best == 6
    clauses = []
    for j in range(8):
        clauses += selector_block((0, 1, 2), j, 3+6*j)
    chart = affine_closure(clauses, 51)
    holes = dual_holes(clauses, chart)
    basis = greedy_basis(holes)
    assert len(holes) == 24 and len(basis) == 19 and deficit(holes, basis) == 8
    return comparisons, cover_checks


if __name__ == '__main__':
    binary_cases = verify_binary()
    local_checks, dictionaries = verify_hard()
    print(f"{binary_cases} exact binary-source decodings, {local_checks} fixed-word minima, "
          f"{dictionaries} dictionary checks; 152-clause obstruction has basis deficit 8")
