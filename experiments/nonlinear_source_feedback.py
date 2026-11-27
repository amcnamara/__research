"""Exact quadratic defect quotients, balanced components, and cyclic gate networks."""

from collections import Counter
from itertools import combinations
from math import prod
from random import Random

from native_quadratic_masks import chart_rows, count, evaluate, literal, times, witness, xor
from semantic_walsh_rank import parity, solve_equations


def apply_forms(forms, word):
    return sum(parity(f & word) << j for j, f in enumerate(forms))


def value(rows, word):
    return sum(evaluate(p, word) << j for j, p in enumerate(rows))


def combine(vectors, selection):
    result = 0
    while selection:
        low = selection & -selection
        result ^= vectors[low.bit_length()-1]
        selection ^= low
    return result


def add_basis(pivots, v):
    while v:
        lead = v.bit_length()-1
        if lead not in pivots:
            pivots[lead] = v
            return True
        v ^= pivots[lead]
    return False


def component_sets(rows, n):
    neighbors = [set() for _ in range(n)]
    for row in rows:
        for monomial in row:
            if monomial.bit_count() == 2:
                i = (monomial & -monomial).bit_length()-1
                j = monomial.bit_length()-1
                neighbors[i].add(j)
                neighbors[j].add(i)
    remaining = set(range(n))
    result = []
    while remaining:
        component = [remaining.pop()]
        for i in component:
            for j in neighbors[i] & remaining:
                remaining.remove(j)
                component.append(j)
        result.append(sorted(component))
    return result


def radical(rows, n):
    constraints = set()
    for row in rows:
        neighbors = [0]*n
        for term in row:
            if term.bit_count() == 2:
                low = term & -term
                high = term ^ low
                neighbors[low.bit_length()-1] ^= high
                neighbors[high.bit_length()-1] ^= low
        constraints.update(filter(None, neighbors))
    return solve_equations([(v, 0) for v in constraints], n)[1]


def try_step(rows, n, cutoff):
    vectors = radical(rows, n)
    offset = value(rows, 0)
    table = None
    if vectors:
        images = [value(rows, r) ^ offset for r in vectors]
    else:
        for sites in component_sets(rows, n):
            if len(sites) > cutoff:
                continue
            basis = [1 << j for j in sites]
            local = {}
            for u in range(1 << len(basis)):
                result = value(rows, combine(basis, u)) ^ offset
                local.setdefault(result, []).append(u)
            output_pivots = {}
            for v in local:
                add_basis(output_pivots, v)
            if len(local) == (1 << len(output_pivots)) and len({len(xs) for xs in local.values()}) == 1:
                vectors, images, table = basis, list(output_pivots.values()), local
                break
        else:
            return None

    pivots = {}
    for v in vectors:
        add_basis(pivots, v)
    keep = [1 << j for j in range(n) if add_basis(pivots, 1 << j)]
    q = len(rows)
    quotient = solve_equations([(v, 0) for v in images], q)[1]
    projected = [xor(p for i, p in enumerate(rows) if v >> i & 1) for v in quotient]
    next_rows = chart_rows(projected, (0, keep), n)
    kernel_bits = len(vectors) - (q - len(quotient))
    return next_rows, keep, vectors, images, quotient, kernel_bits, table


def reduce_map(rows, n, cutoff):
    steps = []
    projection = [1 << j for j in range(len(rows))]
    kernel_bits = 0
    while n:
        step = try_step(rows, n, cutoff)
        if step is None:
            break
        new_rows, keep, vectors, images, quotient, k, table = step
        steps.append((rows, keep, vectors, images, quotient, table))
        projection = [combine(projection, v) for v in quotient]
        kernel_bits += k
        n, rows = len(keep), new_rows
    return n, rows, projection, kernel_bits, steps


def syndrome_rows(rows, b):
    return [p ^ ({0} if b >> i & 1 else set()) for i, p in enumerate(rows)]


def lift_word(reduced, e):
    n, rows, projection, _, steps = reduced
    y = witness(syndrome_rows(rows, apply_forms(projection, e)), n)
    if y is None:
        return None
    targets = [e]
    for _, _, _, _, quotient, _ in steps:
        targets.append(apply_forms(quotient, targets[-1]))
    for target, (old, keep, vectors, images, _, table) in zip(reversed(targets[:-1]), reversed(steps)):
        base = combine(keep, y)
        delta = target ^ value(old, base)
        if table is not None:
            local = table[delta][0]
        else:
            equations = [(sum((image >> j & 1) << i for i, image in enumerate(images)), delta >> j & 1)
                         for j in range(len(old))]
            local = solve_equations(equations, len(vectors))[0]
        y = base ^ combine(vectors, local)
    return y


def weighted_sum(reduced, weights):
    n, rows, projection, k, _ = reduced
    dp = Counter({0: 1})
    for i, (w0, w1) in enumerate(weights):
        col = apply_forms(projection, 1 << i)
        updated = Counter()
        for b, mass in dp.items():
            updated[b] += w0*mass
            updated[b ^ col] += w1*mass
        dp = updated
    return (1 << k)*sum(weight*count(syndrome_rows(rows, b), n) for b, weight in dp.items())


def generic_controls():
    rng = Random(75)
    cases = queries = 0
    for n in range(2, 7):
        for _ in range(15):
            outputs = rng.randrange(1, 7)
            rows = []
            for j in range(outputs):
                p = {v for v in [0]+[1 << i for i in range(n)] if rng.randrange(2)}
                p.update((1 << a) | (1 << b) for a, b in combinations(range(n), 2) if rng.randrange(5) == 0)
                rows.append(p)
            red = reduce_map(rows, n, 3)
            d, terminal, projection, k, _ = red
            actual = Counter(value(rows, x) for x in range(1 << n))
            weights = [(rng.randrange(1, 6), rng.randrange(1, 6)) for i in range(outputs)]
            exact = sum(m*prod(w[e >> i & 1] for i, w in enumerate(weights)) for e, m in actual.items())
            assert weighted_sum(red, weights) == exact
            for e in range(1 << outputs):
                equations = syndrome_rows(terminal, apply_forms(projection, e))
                assert (count(equations, d) << k) == actual[e]
                x = lift_word(red, e)
                assert (x is None) if not actual[e] else value(rows, x) == e
                queries += 1
            cases += 1
    return cases, queries


def chi(word):
    return sum(((word >> i & 1) ^ ((1 ^ (word >> ((i+1)%3) & 1)) & (word >> ((i+2)%3) & 1))) << i
               for i in range(3))


def topology(side):
    cells = side*side
    total = 3*cells
    east = [3*((i//3//side)*side+(i//3+1)%side) + i%3 for i in range(total)]
    north = [3*((i//3+side)%cells) + i%3 for i in range(total)]
    return east, north


def torus_rows(side, boundary):
    east, north = topology(side)
    size = len(east)
    rows = [set() for _ in range(4*size+len(boundary))]
    extra = {i: 4*size+j for j, i in enumerate(sorted(boundary))}
    for i in range(size):
        u, v = 3*(i//3)+(i+1)%3, 3*(i//3)+(i+2)%3
        y, z, r = size+i, 2*size+i, 3*size+i
        rows[y] = literal(y) ^ times(literal(u, True), literal(v))
        rows[z] = literal(z) ^ literal(i) ^ literal(y)
        rows[r] = literal(r) ^ literal(2*size+east[i]) ^ literal(2*size+north[i])
        if i in boundary:
            rows[i] = literal(i, boundary[i]) ^ literal(extra[i])
            rows[extra[i]] = literal(extra[i]) ^ literal(y) ^ literal(r)
        else:
            rows[i] = literal(i) ^ literal(y) ^ literal(r)
    return rows


def torus_lift(side, errors, boundary):
    east, north = topology(side)
    size = len(east)
    mask = (1 << size)-1
    ex, ey, ez, er = [(errors >> (j*size)) & mask for j in range(4)]
    extra = {i: 4*size+j for j, i in enumerate(sorted(boundary))}
    rhs = ex ^ ez ^ er
    for i, fixed in boundary.items():
        rhs ^= (fixed ^ (errors >> extra[i] & 1)) << i
    def neighbors(word):
        return sum(((word >> east[i] ^ word >> north[i]) & 1) << i for i in range(size))
    z = rhs
    for _ in range(side-1):
        z ^= neighbors(z)
    assert z ^ neighbors(z) == rhs
    target = z ^ ey ^ ez
    x = sum(chi((target >> i) & 7) << i for i in range(0, size, 3))
    assert sum(chi((x >> i) & 7) << i for i in range(0, size, 3)) == target
    y = x ^ z ^ ez
    r = neighbors(z) ^ er
    word = x | (y << size) | (z << (2*size)) | (r << (3*size))
    for i in boundary:
        word |= ((y >> i ^ r >> i ^ errors >> extra[i]) & 1) << extra[i]
    return word


def torus_controls():
    rng = Random(13)
    assert [chi(i) for i in range(8)] == [0, 3, 6, 1, 5, 4, 2, 7]
    assert all(chi(chi(i)) == i for i in range(8))
    tested = 0
    for side in (2, 4, 8):
        for boundary in ({}, {0: 0, 1: 1, 2: 0, 3*side: 1}):
            rows = torus_rows(side, boundary)
            for _ in range(36):
                e = rng.getrandbits(len(rows))
                assert value(rows, torus_lift(side, e, boundary)) == e
                tested += 1
            if side == 2:
                plain = reduce_map(rows, len(rows), 0)
                assert (plain[0], len(plain[1])) == (12, 12)
                complete = reduce_map(rows, len(rows), 3)
                assert complete[0] == len(complete[1]) == complete[3] == 0
                assert sum(step[-1] is not None for step in complete[4]) == 4
                simple_weights = [(2, 1)]*len(rows)
                assert weighted_sum(complete, simple_weights) == 3**len(rows)
                for e in (0, 1, rng.getrandbits(len(rows))):
                    assert lift_word(complete, e) == torus_lift(side, e, boundary)
    return tested


def overlapping_controls():
    parts = []
    for base in (0, 3):
        parts.append([literal(base+i) ^ times(literal(base+(i+1)%3, True), literal(base+(i+2)%3))
                      for i in range(3)])
    left, right = parts
    rows = left[:2] + [left[2] ^ right[0]] + right[1:] + [times(literal(6), literal(7))]
    reduced = reduce_map(rows, 8, 3)
    d, terminal, projection, k, stages = reduced
    assert (d, len(terminal), k) == (2, 1, 1)
    assert any(step[-1] is not None for step in stages)
    actual = Counter(value(rows, x) for x in range(256))
    for e in range(64):
        assert actual[e] == count(syndrome_rows(terminal, apply_forms(projection, e)), d) << k
    # A connected, nondegenerate path phase with 40 remaining input bits.
    n = 40
    phase = [{3 << i for i in range(n-1)}]
    red = reduce_map(phase, n, 3)
    assert (red[0], len(red[1])) == (40, 1)
    nzero = ((1 << n) + (1 << (n//2)))//2
    assert count(phase, n) == nzero
    assert weighted_sum(red, [(3, 2)]) == 3*nzero + 2*((1 << n)-nzero)
    return len(actual), n


def hard_controls():
    rng = Random(61)
    checked = 0
    for _ in range(12):
        n = 4
        scopes = ((0, 1, 2), (3, 2, 1))
        forbidden = [rng.randrange(8) for sites in scopes]
        rows = []
        for k, (sites, f) in enumerate(zip(scopes, forbidden)):
            a, b, c = [literal(i, not (f >> j & 1)) for j, i in enumerate(sites)]
            u, v = literal(n+2*k), literal(n+2*k+1)
            rows.extend([u ^ times(a, b), v ^ times(u, c), v])
        # Two irrelevant dummy coordinates on each pin packet.
        total = n+4*len(scopes)
        reduced = reduce_map(rows, total, total)
        assert len(reduced[1]) == 2*len(scopes)
        for x in range(1 << n):
            original = sum(all((x >> i & 1) == (f >> j & 1) for j, i in enumerate(sites))
                           for sites, f in zip(scopes, forbidden))
            best = min(value(rows, x | (helper << n)).bit_count() for helper in range(1 << (2*len(scopes))))
            assert best == original
            checked += 1
    return checked


if __name__ == "__main__":
    print("Random maps and exact error fibers:", *generic_controls())
    print("Defects with overlapping images and input dimension in the final one-defect test:", *overlapping_controls())
    print("Torus/old-boundary defect words inverted:", torus_controls())
    print("Obstructed two-clause source words and exact lifts:", hard_controls())
