"""Recover AND/XOR constraints from bare clauses and count by affine groups."""

from itertools import combinations, permutations, product
from math import comb

from homogeneous_grid_bias import rank, spaces


def clause(*literals):
    return tuple(sorted(literals))


def affine_clauses(scope, bit):
    return {clause(*(-v if val else v for v, val in zip(scope, assignment)))
            for assignment in product(range(2), repeat=len(scope)) if sum(assignment)%2 != bit}


def and_clauses(a, b, z):
    return {clause(-z, a), clause(-z, b), clause(z, -a, -b)}


def parse(clauses):
    n = max(abs(v) for c in clauses for v in c)
    covered, affine, gates = set(), [], []
    scopes = {tuple(sorted(abs(v) for v in c)) for c in clauses}
    for scope in scopes:
        for bit in range(2):
            template = affine_clauses(scope, bit)
            if template <= clauses:
                covered.update(template)
                affine.append((sum(1 << (v-1) for v in scope), bit))
        if len(scope) == 3:
            for a, b, z in permutations(scope):
                if a > b:
                    continue
                for s, t, u in product((1, -1), repeat=3):
                    tpl = and_clauses(s*a, t*b, u*z)
                    if tpl <= clauses:
                        covered.update(tpl)
                        gates.append((s*a, t*b, u*z))
    assert covered == clauses
    return n, affine, gates


def parity(x):
    return x.bit_count()%2


def affine_space(n, rows):
    pivots = {}
    for mask, bit in rows:
        while mask and mask.bit_length() in pivots:
            old, val = pivots[mask.bit_length()]
            mask ^= old
            bit ^= val
        if mask:
            pivots[mask.bit_length()] = (mask, bit)
        elif bit:
            return None
    forms = []
    dim = 0
    for i in range(n):
        if i+1 in pivots:
            mask, bit = pivots[i+1]
            form = bit
            for j, x in enumerate(forms):
                if mask >> j & 1:
                    form ^= x
            forms.append(form)
        else:
            dim += 1
            forms.append(1 << dim)
    return dim, forms  # Bit zero in each form is the affine constant.


def reduce_form(x, basis):
    for p in sorted(basis, reverse=True):
        if x >> (p.bit_length()-1) & 1:
            x ^= p
    return x


def find_cover(planes, limit, basis=()):
    for a, b in planes:
        x, y = reduce_form(a, basis), reduce_form(b, basis)
        if x and y and x != y:
            if not limit:
                return None
            for z in (x, y, x^y):
                ans = find_cover(planes, limit-1, (*basis, z))
                if ans is not None:
                    return ans
            return None
    return basis


def group_count(clauses):
    n, linear, gates = parse(clauses)
    sol = affine_space(n, linear)
    if sol is None:
        return 0, 0
    dim, forms = sol
    rows = [tuple(forms[abs(v)-1] ^ (v < 0) for v in g) for g in gates]
    planes = [(a >> 1, b >> 1) for a, b, _ in rows]
    for k in range(dim+1):
        basis = find_cover(planes, k)
        if basis is not None:
            break
    total = 0
    for values in product(range(2), repeat=k):
        subdim, coords = affine_space(dim, zip(basis, values))

        def restrict(form):
            v = form & 1
            for j, c in enumerate(coords, start=1):
                if form >> j & 1:
                    v ^= c
            return v

        local_rows = []
        for row in rows:
            a, b, z = map(restrict, row)
            # Read affine coefficients by evaluating the reduced AND equation.
            def evaluate(word):
                word = 1 | (word << 1)
                return (parity(a & word) & parity(b & word)) ^ parity(z & word)
            constant = evaluate(0)
            mask = sum((evaluate(1 << j) ^ constant) << j for j in range(subdim))
            local_rows.append((mask, constant))
        accepted = affine_space(subdim, local_rows)
        if accepted is not None:
            total += 1 << accepted[0]
    return total, k


def mixed_formula(n, edges, signs):
    cnf = set()
    for j, ((u, v), sign) in enumerate(zip(edges, signs)):
        a, b = n+2*j+1, n+2*j+2
        cnf |= and_clauses(u+1, v+1, a)
        cnf |= affine_clauses((u+1, v+1, b), sign)
        cnf |= affine_clauses((a, b), 0)
    return cnf


def check_formulas():
    cases = 0
    selected = {}
    for n, edges in ((3, [(0, 1), (1, 2), (0, 2)]),
                     (4, [(0, 1), (1, 2), (2, 3), (0, 3)]),
                     (5, list(product(range(2), range(2, 5))))):
        expected_k = n-max(mask.bit_count() for mask in range(1 << n)
                           if all(not (mask >> u & mask >> v & 1) for u, v in edges))
        for signs in product(range(2), repeat=len(edges)):
            count, k = group_count(mixed_formula(n, edges, signs))
            expected = sum(all(int(x[u] or x[v]) == b for (u, v), b in zip(edges, signs))
                           for x in product(range(2), repeat=n))
            assert (count, k) == (expected, expected_k)
            selected[n, sum(signs)] = count
            cases += 1
    for n in range(3, 9):
        for bad in (0, 1):
            cnf = {(1,)}
            for i in range(n):
                cnf |= affine_clauses((i+1, (i+1)%n+1), int(i == 0 and bad))
            assert group_count(cnf) == (1-bad, 0)
            cases += 1
    return cases, [selected[4, s] for s in (0, 1, 4)]


def wedge(x, y, n):
    return sum((((x >> i & y >> j) ^ (x >> j & y >> i)) & 1) << t
               for t, (i, j) in enumerate(combinations(range(n), 2)))


def check_hybrid():
    n = 3
    lines = [b for b in spaces(n) if len(b) == 2]
    checks = 0
    for subset in range(1 << len(lines)):
        fam = [b for i, b in enumerate(lines) if subset >> i & 1]
        costs = []
        for w in spaces(n):
            # spaces() uses low-index pivots; adapt reduction accordingly.
            def red(x):
                for v in w:
                    pivot = v & -v
                    if x & pivot:
                        x ^= v
                return x
            r = rank(wedge(red(x), red(y), n) for x,y in fam)
            costs.append((len(w), r))
        assert min(h+r for h, r in costs) == min(h for h, r in costs if r == 0)
        checks += 1
    return checks


def check_oblique_grids():
    results = []
    for ell in (2, 3, 4):
        n = ell*ell
        edges = [(i+1, j+1) for i in range(n) for j in (i+1, i+ell)
                 if j < n and (j == i+ell or i//ell == j//ell)]
        g, h = n+1, n+2
        labels = [[0]*len(edges), [int(a == 1 or b == 1) for a, b in edges],
                  [int(i == 0) for i in range(len(edges))]]
        for bits, expected in zip(labels, [2**(n-1)+1, 1, 0]):
            clauses = {(-1,)} | affine_clauses((g, n), 0)
            for i, ((a, b), bit) in enumerate(zip(edges, bits)):
                u, d, v, z = range(n+3+4*i, n+7+4*i)
                clauses |= affine_clauses((a, b, u), 0)
                clauses |= affine_clauses((u, g, d), 0)
                clauses |= affine_clauses((d, h, v), 0)
                clauses |= and_clauses(u, v, z)
                clauses.add((z if bit else -z,))
            count, k = group_count(clauses)
            assert count == expected and k <= 1
            results.append(count)
    return results


def check_matching():
    entries = 0
    for k in range(1, 10):
        mid = [sum(1 << j for j in s) for s in combinations(range(k), k//2)]
        assert len(mid) == comb(k, k//2)
        for a, b in product(mid, repeat=2):
            assert (a & ~b == 0) == (a == b)
            entries += 1
        n, h = 2*k, 2*k
        m = n+h
        r = m+2
        # The ratio condition at C²=2^m with all denominators cleared.
        assert (1 << h)+(1 << (2*r))-1 > (len(mid)-1)*(1 << (m+h))
    return entries


if __name__ == "__main__":
    print("raw-CNF cases and four-cycle counts:", check_formulas())
    print("all three-variable plane families:", check_hybrid())
    print("oblique grid counts:", check_oblique_grids())
    print("middle-layer entries:", check_matching())
