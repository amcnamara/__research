"""Check projected wildcard examples, local charge obstructions, and flat comparisons."""

from itertools import combinations, product
from random import Random

from cohomological_private_agreement import encode, split_occurrences, valid_side


K4 = list(combinations(range(4), 2))
DEMAND = [1, 0, 0, 0]
LITERAL_OPTION = (0, 0, 1, 1, 2, 3)


def consistent(rows, p):
    """Sparse augmented elimination modulo p. Each row stores its RHS at key -1."""
    pivots = {}
    for row in rows:
        row = {j: a % p for j, a in row.items() if a % p}
        while True:
            col = max(row, default=-1)
            if col < 0:
                if row.get(-1):
                    return False
                break
            if col not in pivots:
                inv = pow(row[col], -1, p)
                pivots[col] = {j: a * inv % p for j, a in row.items()}
                break
            coeff = row[col]
            for j, a in pivots[col].items():
                val = (row.get(j, 0) - a * coeff) % p
                if val:
                    row[j] = val
                else:
                    row.pop(j, None)
    return True


def marginal_system(p, demand, possible_star):
    """One mass for each valid row tuple and agreement at both ends of each edge."""
    normalizations = []
    marginals = [{} for _ in range(len(K4) * (p + 1))]
    next_column = 0
    for v, required in enumerate(demand):
        incident = [(j, 1 if a == v else -1) for j, (a, b) in enumerate(K4) if v in (a, b)]
        norm = {-1: 1}
        for vals in product(*(range(p + int(j == possible_star)) for j, _ in incident)):
            if p not in vals and (sum(s * x for (_, s), x in zip(incident, vals)) - required) % p:
                continue
            norm[next_column] = 1
            for (j, sign), val in zip(incident, vals):
                marginals[(p + 1) * j + val][next_column] = sign
            next_column += 1
        normalizations.append(norm)
    return consistent(normalizations + marginals, p)


def one_star_table(p):
    table = {}
    for word in product(range(p + 1), repeat=6):
        if word.count(p) == 1 and valid_side(p, K4, DEMAND, word):
            table.setdefault(word.index(p), word)
    assert len(table) == len(K4)
    return table


def multi_side(p, count):
    edges = [(a + 4*i, b + 4*i) for i in range(count) for a, b in K4]
    return p, edges, DEMAND * count


def wildcard_formula(n, triples):
    clauses = [(triple, sign) for triple in triples for sign in (0, 1)]
    conflicts = set()
    for j, (triple, truth_needed) in enumerate(clauses):
        for f, option in enumerate(LITERAL_OPTION):
            if option == 3:
                conflicts.update((6*n + e, 6*j + f) for e in range(5))
            else:
                v = triple[option]
                conflicts.update((6*v + e, 6*j + f) for e in range(6)
                                 if int(e >= 3) != truth_needed)
    sides = [multi_side(2, n + 1), multi_side(3, len(clauses))]
    raw, functions = encode(sides, conflicts)
    origins, mixed = split_occurrences(raw)
    port_number = next(i + 1 for i, (s, e, vals) in enumerate(functions)
                       if (s, e, vals) == (0, 6*n + 5, {2}))
    port = next(i for i, old in origins.items() if old == port_number)
    return clauses, conflicts, raw, functions, origins, mixed, port


def check_raw_witness(tables, n, data, bits, escape):
    clauses, conflicts, raw, functions, origins, mixed, port = data
    left = [3 * (bits >> i & 1) for i in range(n)] + [5 if escape else 0]
    right = []
    for triple, need in clauses:
        option = 3 if escape else next(j for j, v in enumerate(triple) if (bits >> v & 1) == need)
        right.append(LITERAL_OPTION.index(option))
    words = [sum((tables[p][e] for e in selected), ()) for p, selected in zip((2, 3), (left, right))]
    assert all(words[0][e] != 2 or words[1][f] != 3 for e, f in conflicts)
    raw_vals = [False] + [words[s][e] in vals for s, e, vals in functions]
    assert all(any(raw_vals[abs(l)] == (l > 0) for l in c) for c in raw)
    val = {i: raw_vals[old] for i, old in origins.items()}
    assert val[port] == escape
    assert all(any(val[abs(l)] == (l > 0) for l in c) for c in mixed)


def check_fano():
    triples = sorted({tuple(sorted((i - 1, j - 1, (i ^ j) - 1)))
                      for i, j in combinations(range(1, 8), 2)})
    tables = {p: one_star_table(p) for p in (2, 3)}
    reports = []
    for test in (triples, triples[:-1]):
        data = wildcard_formula(7, test)
        clauses, conflicts, _, _, origins, mixed, _ = data
        first = {}
        for bits, escape in product(range(128), (0, 1)):
            left = [6*v + 3 * (bits >> v & 1) for v in range(7)] + [42 + 5 * escape]
            has_extension = all(any(all((e, 6*j + f) not in conflicts for e in left)
                                    for f in range(6)) for j in range(len(clauses)))
            truth = all(len({bits >> v & 1 for v in triple}) == 2 for triple in test)
            assert has_extension == (truth or bool(escape))
            if has_extension:
                first.setdefault(escape, bits)
        assert sorted(first) == ([1] if len(test) == 7 else [0, 1])
        for esc, bits in first.items():
            check_raw_witness(tables, 7, data, bits, esc)
        reports.append((len(origins), len(mixed), sorted(first)))
    return reports


def flats(n, k):
    space = (1 << (1 << n)) - 1
    hypers = set()
    for mask in range(1, 1 << n):
        positive = sum(1 << x for x in range(1 << n) if (mask & x).bit_count() % 2)
        hypers.update((positive, space ^ positive))
    cur = {space}
    for _ in range(k):
        cur |= {f & h for f in cur for h in hypers}
    return cur - {0}


def basis_points(n, k, points):
    monomials = [mask for mask in range(1 << n) if mask.bit_count() <= k]
    pivots, out = {}, 0
    for x in range(1 << n):
        if not points & (1 << x):
            continue
        vec = sum(1 << j for j, m in enumerate(monomials) if (x & m) == m)
        while vec:
            idx = vec.bit_length() - 1
            if idx not in pivots:
                pivots[idx] = vec
                out |= 1 << x
                break
            vec ^= pivots[idx]
    return out


def check_flats():
    rng = Random(74123)
    pair_tests = 0
    for n, k in product(range(1, 5), range(1, 4)):
        family = flats(n, k)
        for _ in range(28):
            a, b = (rng.getrandbits(1 << n) for _ in range(2))
            ba, bb = (basis_points(n, k, p) for p in (a, b))
            assert all(bool(f & p) == bool(f & basis) for p, basis in ((a, ba), (b, bb))
                       for f in family)
            pair_tests += 1
    n = 5
    f2 = [f for f in flats(n, 2) if f & 1]
    edges = list(combinations(range(n), 2))
    color_tests = 0
    for _ in range(50):
        es = [edge for edge in edges if rng.randrange(2)]
        pts = sum(1 << ((1 << i) | (1 << j)) for i, j in es)
        additive = any(not (f & pts) for f in f2)
        colorable = any(all(c[i] != c[j] for i, j in es) for c in product(range(4), repeat=n))
        assert additive == colorable
        color_tests += 1
    all_edges = sum(1 << ((1 << i) | (1 << j)) for i, j in edges)
    assert not any(not (f & all_edges) for f in f2)
    return pair_tests, color_tests + 1



def check_quadratic_flats():
    checked = 0
    for h in range(1, 4):
        dimension = 2 * h
        spaces = {frozenset({0})}
        for _ in range(dimension):
            larger = {subspace | {x ^ delta for x in subspace}
                      for subspace in spaces for delta in range(1 << dimension) if delta not in subspace}
            if larger:
                # Test each dimension once before going to the next.
                for subspace in larger:
                    singular = all(((x & ((1 << h) - 1)) & (x >> h)).bit_count() % 2 == 0
                                   for x in subspace)
                    if len(subspace) > 1 << h:
                        assert not singular
                    checked += 1
                if len(next(iter(larger))) == 1 << h:
                    assert frozenset(range(1 << h)) in larger
                spaces = larger
    return checked


def check_transcripts():
    rng = Random(594)
    checks = 0
    for q in range(1, 7):
        for _ in range(20):
            oracle = [rng.randrange(2) for _ in range(1 << q)]
            accepts = [rng.randrange(2) for _ in range(1 << q)]
            true = 1
            for _ in range(q):
                true = 2*true + oracle[true]
            true -= 1 << q
            possible = []
            for t in range(1 << q):
                node = 1
                for j in reversed(range(q)):
                    answer = (t >> j) & 1
                    if answer and not oracle[node]:
                        break
                    node = 2*node + answer
                else:
                    possible.append(t)
            m = max(2*t for t in possible)
            enlarged = max(2*t + 1 - accepts[t] for t in possible)
            assert max(possible) == true and enlarged - m == 1 - accepts[true]
            checks += 1
    return checks



def span_rank(vectors, p):
    pivots = {}
    for vec in vectors:
        v = list(vec)
        for j in range(len(v)):
            f = v[j]
            if not f:
                continue
            if j in pivots:
                v = [(x - f*y) % p for x, y in zip(v, pivots[j])]
            else:
                inv = pow(f, -1, p)
                pivots[j] = [x*inv % p for x in v]
                break
    return len(pivots)


def check_quotient_obligations():
    rng = Random(629)
    target_masks = 0
    separating_duals = 0
    for _ in range(72):
        p = rng.choice([2, 3])
        m, n = rng.randint(2, 5), rng.randint(1, 4)
        columns = [tuple(rng.randrange(p) for _ in range(m)) for _ in range(n)]
        demand = tuple(rng.randrange(p) for _ in range(m))
        attainable = set()
        for values in product(range(p + 1), repeat=n):
            mask = sum(1 << e for e, x in enumerate(values) if x == p)
            valid = True
            for j in range(m):
                if any(x == p and col[j] for x, col in zip(values, columns)):
                    continue
                if (sum(x*col[j] for x, col in zip(values, columns)) - demand[j]) % p:
                    valid = False
                    break
            if valid:
                attainable.add(mask)
        d = m - span_rank(columns, p)
        duals = [lam for lam in product(range(p), repeat=m)
                 if sum(x*y for x, y in zip(lam, demand)) % p
                 and all(sum(x*y for x, y in zip(lam, col)) % p == 0 for col in columns)]
        for mask in range(1 << n):
            freed = {j for e, col in enumerate(columns) if mask >> e & 1
                     for j, a in enumerate(col) if a}
            vectors = columns + [tuple(int(i == j) for i in range(m)) for j in freed]
            rank = span_rank(vectors, p)
            assert (span_rank(vectors + [demand], p) == rank) == (mask in attainable)
            if mask in attainable:
                assert any(s & mask == s and s.bit_count() <= d for s in attainable)
            else:
                lam = next(lam for lam in duals if all(lam[j] == 0 for j in freed))
                new_edges = sum(1 << e for e, col in enumerate(columns)
                                if any(a and weight for a, weight in zip(col, lam)))
                assert all(s & new_edges for s in attainable)
                assert not (mask & new_edges)
                separating_duals += 1
            target_masks += 1
    return target_masks, separating_duals



def check_center_column():
    triangle = [(0, 1), (1, 2), (2, 0)]
    for z in range(2):
        realized = set()
        for values in product(range(3), repeat=3):
            for v in range(3):
                incident = [x for e, x in zip(triangle, values) if v in e]
                if 2 not in incident and (sum(incident) + z * int(v < 2)) % 2 != int(v == 0):
                    break
            else:
                realized.add(sum(1 << j for j, a in enumerate(values) if a == 2))
        assert realized == set(range(1, 8))
    for length in range(1, 25):
        base = [tuple(int(i in (3*j + a, 3*j + b)) for i in range(3*length))
                for j in range(length) for a, b in triangle]
        center = tuple(int(i % 3 < 2) for i in range(3*length))
        assert 3*length - span_rank(base + [center], 2) == length
    return 24


def main():
    counts = 0
    for p, v in product((2, 3), range(4)):
        demand = [int(i == v) for i in range(4)]
        for released in range(-1, 6):
            assert marginal_system(p, demand, released) == (released >= 0)
            counts += 1
        assert marginal_system(p, [0]*4, -1)
        counts += 1
    print(f"{counts} modular row-marginal feasibility tests")
    masks, duals = check_quotient_obligations()
    print(f"{masks} affine-system wildcard masks and {duals} dual obligations")
    print(f"{check_center_column()} connected central block ranks; both numerical star-control values")
    print(f"Fano/deletion (occurrence variables, clauses, feasible port bits): {check_fano()}")
    pair_tests, color_tests = check_flats()
    print(f"{pair_tests} paired flat profiles; {color_tests} four-colour rank-two checks")
    print(f"{check_quadratic_flats()} nonzero-dimensional subspaces; {check_transcripts()} oracle decision trees")


if __name__ == "__main__":
    main()
