"""Quadratic mask counts, native private pivots and public-word compression."""
from itertools import combinations, product
from random import Random
from fractions import Fraction

from semantic_walsh_rank import parity, solve_equations
from frobenius_fiber_contrasts import gauss_sum


def xor(rows):
    out = set()
    for row in rows:
        out.symmetric_difference_update(row)
    return out


def times(a, b):
    return xor(({u | v} for u in a for v in b))


def literal(site, negated=False):
    return ({0} if negated else set()) | {1 << site}


def failure(a, b, c):
    return times(xor([{0}, a, b]), xor([{0}, a, c]))


def evaluate(poly, x):
    return sum(x & term == term for term in poly) % 2


def split(rows):
    pivots, affine = {}, []
    for original in rows:
        row = set(original)
        while True:
            pivot = max((v for v in row if v.bit_count() == 2), default=0)
            if not pivot:
                if row:
                    affine.append((sum(v for v in row if v), int(0 in row)))
                break
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row.symmetric_difference_update(pivots[pivot])
    return list(pivots.values()), affine


def chart_rows(rows, chart, n):
    origin, basis = chart
    forms = []
    for i in range(n):
        form = {1 << a for a, v in enumerate(basis) if (v >> i) & 1}
        if (origin >> i) & 1:
            form.add(0)
        forms.append(form)
    def replace(mask):
        if not mask:
            return {0}
        low = mask & -mask
        left = forms[low.bit_length()-1]
        rest = mask ^ low
        return times(left, forms[rest.bit_length()-1]) if rest else left
    return [xor(replace(term) for term in row) for row in rows]


def count(rows, n):
    quadratics, affine = split(rows)
    if affine:
        chart = solve_equations(affine, n)
        if chart is None:
            return 0
        return count(chart_rows(quadratics, chart, n), len(chart[1]))
    total = 0
    for choose in product((0, 1), repeat=len(quadratics)):
        phase = xor(row for row, pick in zip(quadratics, choose) if pick)
        total += gauss_sum(n, lambda x: evaluate(phase, x))
    result = Fraction(total, 1 << len(quadratics))
    assert result.denominator == 1
    return int(result)


def witness(rows, n):
    if count(rows, n) == 0:
        return None
    word = 0
    for j in range(n):
        if count(rows + [literal(j)], n) == 0:
            word |= 1 << j
            rows = rows + [literal(j, True)]
        else:
            rows = rows + [literal(j)]
    return word


def mask_checks():
    rng = Random(491)
    cases = 0
    for n in (3, 4, 5):
        for _ in range(48):
            tests = [failure(*(literal(i, rng.randrange(2)) for i in rng.sample(range(n), 3)))
                     for _ in range(6)]
            rows = [xor(row for row in tests if rng.randrange(2)) for _ in range(rng.randrange(6))]
            rows += [literal(rng.randrange(n), rng.randrange(2)) for _ in range(rng.randrange(3))]
            solutions = {x for x in range(1 << n) if all(evaluate(q, x) == 0 for q in rows)}
            assert count(rows, n) == len(solutions)
            word = witness(rows, n)
            assert word in solutions if solutions else word is None
            cases += 1
    tetra = [failure(*(literal(i) for i in face)) for face in combinations(range(4), 3)]
    quads, affine = split(tetra)
    assert len(quads) == 3 and affine == [(15, 0)]
    chart = solve_equations(affine, 4)
    assert len(split(chart_rows(quads, chart, 4))[0]) == 1
    assert count(tetra, 4) == 6
    return cases


def guarded():
    # One full six-context square, 24 forbidden rows, four ternary ORs per row.
    contexts = [[3*r+j for j in range(3)] for r in range(3)]
    contexts.extend([[3*r+j for r in range(3)] for j in range(3)])
    used = 12
    triples = []
    for context, cols in enumerate(contexts):
        for pattern in product((0, 1), repeat=3):
            if sum(pattern) % 2 == int(context == 5):
                continue
            old = [literal(i) for i in range(3)]
            g = [literal(v+3, b) for v, b in zip(cols, pattern)]
            a, b, c = old
            d, e, f = g
            u, v, w = [literal(used+j) for j in range(3)]
            used += 3
            triples.extend(((a,b,u), (u ^ {0},c,v), (v ^ {0},d,w), (w ^ {0},e,f)))
    references = list(range(used, used+len(triples)))
    used += len(triples)
    native, pinned, masks = [], [], []
    for (a,b,c), i in zip(triples, references):
        s = literal(used)
        used += 1
        q1, q2 = failure(a,b,s), failure(s ^ {0},c,literal(i))
        q2_fixed = failure(s ^ {0},c,set())
        native.extend((q1,q2))
        pinned.extend((q1,q2_fixed))
        masks.append(q1 ^ q2_fixed)
    edges = list(zip(references, references[1:]+references[:1]))
    edges += edges[::8]
    for i, j in edges:
        z = literal(used)
        used += 1
        native.extend([failure(literal(i),literal(j,True), z ^ flip) for flip in (set(), {0})])
    quads, affine = split(native)
    assert len(triples) == 96 and len(quads) == 192+len(edges)
    assert set(affine) == {((1 << i) ^ (1 << j),0) for i,j in edges}
    assert len(solve_equations(affine, used)[1]) == used - len(references) + 1
    assert len(split(pinned)[0]) == 192 and len(split(masks)[0]) == 96
    return len(native)


def check_pair_masks():
    rows = 0
    for a,b,c,r in product(range(2), repeat=4):
        q = []
        for s in range(2):
            f1, f2 = int(a == b == s), int((1^s) == c == r)
            q.append(f1 ^ f2)
            assert q[-1] == (1 ^ a ^ b ^ (a*b) ^ (c*r) ^ (s*(a^b^c^r)))
            rows += 1
        assert min(q) == int(a == b == c == r)
    return rows


def check_guard_flags():
    contexts = [(3*i,3*i+1,3*i+2) for i in range(3)]
    contexts += [(j,j+3,j+6) for j in range(3)]
    bads = [(ix, row) for ix in range(6) for row in product(range(2), repeat=3)
            if sum(row) % 2 != (ix == 5)]
    isolates = {}
    for square in product(range(2), repeat=9):
        bad = [j for j, (ix, pat) in enumerate(bads)
               if tuple(square[v] for v in contexts[ix]) == pat]
        if len(bad) == 1:
            isolates[bad[0]] = square
    assert len(isolates) == 24
    checks = 0
    for focus, square in isolates.items():
        for j, (ix, pattern) in enumerate(bads):
            d,e,f = (square[v] ^ bit for v, bit in zip(contexts[ix], pattern))
            for marks in product(range(2), repeat=2):
                if focus == j and not any(marks):
                    continue
                if focus == j:
                    h1,h2,h3 = marks[1],0,0
                else:
                    h1,h2,h3 = 1,1,1-d
                rows = ((0,0,h1), (1-h1,0,h2), (1-h2,d,h3), (1-h3,e,f))
                for i,(a,b,c) in enumerate(rows):
                    want = marks[i] if i < 2 else 0
                    assert any(int(a == b == s) == want and not (1-s == c == 0)
                               for s in range(2))
                checks += 1
    return checks


def check_sketch_bound():
    checked = 0
    m = 3
    for r in range(3):
        for rows in product(range(1 << (2*m)), repeat=r):
            kernel = [z for z in range(1 << m) if all(parity(z & mask) == 0 for mask in rows)]
            assert max(z.bit_count() for z in kernel) >= m-r
            for z in kernel:
                # First row per clause set to z_i, second row passes. Source is all false
                # for z_i=1, else its third literal is true. Choose s accordingly.
                for i in range(m):
                    bit = (z >> i) & 1
                    a = b = 0
                    c = s = 1-bit
                    assert int(a == b == s) == bit and not ((1^s) == c == 0)
            checked += 1
    return checked


def check_projection():
    rng = Random(547)
    n = 7
    scopes = [sum(1 << i for i in sites) for sites in combinations(range(n), 3)]
    tests = [(scope, (scope & -scope)) for scope in scopes]
    checks = 0
    for k in range(4):
        for _ in range(16):
            indicator = {0}
            for _ in range(k):
                # Vanishing at the origin fixes a known accepted word.
                terms = {1 << i for i in range(n) if rng.randrange(3) == 0}
                terms |= {(1 << i) | (1 << j) for i, j in combinations(range(n), 2)
                          if rng.randrange(5) == 0}
                indicator = times(indicator, terms ^ {0})
            support = max(indicator, key=int.bit_count)
            assert support.bit_count() <= 2*k
            seen = set()
            worst = 0
            for word in range(1 << n):
                if evaluate(indicator, word):
                    seen.add(word & ~support)
                    worst = max(worst, sum(word & scope == bad for scope, bad in tests))
            assert len(seen) == 1 << (n-support.bit_count())
            assert 8*worst >= sum(not (scope & support) for scope in scopes)
            checks += len(seen)
    return checks


if __name__ == '__main__':
    print(f"{mask_checks()} mask counts and witness extractions, {check_pair_masks()} pair-mask rows, "
          f"{guarded()} raw guarded tests, {check_guard_flags()} square flag patterns, "
          f"{check_sketch_bound()} linear sketches and {check_projection()} outside projections passed")
