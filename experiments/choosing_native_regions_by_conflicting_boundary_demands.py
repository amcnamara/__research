"""Control signed high-degree elimination, lifted words and biclique loss budgets."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from choosing_copy_orientations_after_nae_tree_projection import lift, passes, project, signed_chain


def star_tables(lists):
    return [(i, j, tuple(a) + tuple(-v for v in b))
            for (i, a), (j, b) in combinations(enumerate(lists), 2)]


def demand_counts(lists, bits):
    colors = Counter()
    for row in lists:
        values = {bits[abs(v)] ^ (v < 0) for v in row}
        if len(values) == 1:
            colors[values.pop()] += 1
    return colors


def affine_count(n, equations):
    pivots = {}
    for mask, value in equations:
        while mask:
            pivot = mask.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (mask, value)
                break
            other, rhs = pivots[pivot]
            mask ^= other
            value ^= rhs
        else:
            if value:
                return 0
    return 1 << (n - len(pivots))


def affine_mean(n, equations, lists):
    total = affine_count(n, equations)
    if not total:
        return None
    table = {}
    for state in product(range(3), repeat=len(lists)):
        pins = [(1 << (abs(v)-1), color ^ (v < 0))
                for color, row in zip(state, lists) if color < 2 for v in row]
        table[state] = affine_count(n, equations + pins)
    for i in range(len(lists)):
        for state in table:
            if state[i] == 2:
                children = [state[:i] + (color,) + state[i+1:] for color in (0, 1)]
                table[state] -= sum(table[t] for t in children)
    assert sum(table.values()) == total and min(table.values()) >= 0
    return Fraction(sum(mass * min(s.count(0), s.count(1)) for s, mass in table.items()), total)


def affine_controls(rng):
    checks = 0
    for _ in range(36):
        n = 7
        anchor = rng.randrange(1 << n)
        eqs = [(m, (m & anchor).bit_count() % 2)
               for m in rng.sample(range(1, 1 << n), rng.randrange(1, 6))]
        groups = [[tuple(v*rng.choice((-1,1)) for v in rng.sample(range(1,n+1), rng.randint(1, 4)))
                   for _ in range(rng.randint(2, 4))] for _ in range(3)]
        brute = []
        for mask in range(1 << n):
            if all((mask & m).bit_count() % 2 == b for m,b in eqs):
                bits = {v: mask >> (v-1) & 1 for v in range(1,n+1)}
                counts = [demand_counts(group, bits) for group in groups]
                brute.append(sum(min(c[0], c[1]) for c in counts))
        initial = sum(affine_mean(n, eqs, group) for group in groups)
        assert initial == Fraction(sum(brute), len(brute))
        prev = initial
        for i in range(n):
            candidates = []
            for bit in (0, 1):
                extra = eqs + [(1 << i, bit)]
                if affine_count(n, extra):
                    candidates.append((sum(affine_mean(n, extra, group) for group in groups), bit))
            cur, chosen = min(candidates)
            eqs.append((1 << i, chosen))
            assert cur <= prev
            prev = cur
            checks += 1
        assert prev.denominator == 1
    lists = [tuple(range(6*j+1, 6*j+7)) for j in range(3)]
    assert affine_mean(18, [], lists)/15 == Fraction(63, 655360)
    return checks


def loss_controls(rng):
    checked = 0
    for _ in range(80):
        n = rng.randrange(3, 8)
        lists = [tuple(v * rng.choice((-1, 1)) for v in rng.sample(range(1, n+1), rng.randint(1, n)))
                 for _ in range(rng.randint(2, 6))]
        pairs = star_tables(lists)
        for vals in product(range(2), repeat=n):
            bits = dict(enumerate(vals, 1))
            c = demand_counts(lists, bits)
            cost = min(sum(not passes((n+1, *row), {**bits, n+1: z}) for row in lists)
                       for z in (0, 1))
            conflicts = sum(not passes(row, bits) for _, _, row in pairs)
            assert cost == min(c[0], c[1])
            assert conflicts == c[0] * c[1]
            checked += 1

    for width in range(3, 9):
        chain, end = signed_chain(list(range(1, width+1)), width+1)
        private = range(width+1, end)
        for vals in product(range(2), repeat=width):
            high = dict(enumerate(vals, 1))
            best = min(sum(not passes(row, high | dict(zip(private, lows))) for row in chain)
                       for lows in product(range(2), repeat=len(private)))
            assert best == (len(set(vals)) == 1)
    return checked


def budgets():
    n = 5
    edges = list(combinations(range(n), 2))
    realized = [0] * (1 << len(edges))
    # Enumerate actual center demands. Color 2 denotes a nonmonochromatic list.
    for state in product(range(3), repeat=n):
        conflicts = sum(1 << e for e, (i,j) in enumerate(edges) if {state[i], state[j]} == {0,1})
        realized[conflicts] = max(realized[conflicts], min(state.count(0), state.count(1)))
    # Any superset of a realized conflict graph can be omitted.
    for e in range(len(edges)):
        for d in range(len(realized)):
            if d >> e & 1:
                realized[d] = max(realized[d], realized[d ^ (1 << e)])
    for d, true_loss in enumerate(realized):
        adj = [set() for _ in range(n)]
        for e, (i,j) in enumerate(edges):
            if d >> e & 1:
                adj[i].add(j)
                adj[j].add(i)
        has_square = any(len(adj[i] & adj[j]) >= 2 for i,j in edges)
        assert true_loss == (2 if has_square else int(bool(d)))
    for q in (2, 3, 5, 7):
        lines = [{(x, (a*x+b) % q) for x in range(q)} for a in range(q) for b in range(q)]
        assert sum(map(len, lines)) == q**3
        assert all(len(a & b) <= 1 for a,b in combinations(lines, 2))
    return len(realized)


def dependency_degrees(rows):
    incidences = defaultdict(set)
    for i, row in enumerate(rows):
        for a in row:
            incidences[abs(a)].add(i)
    return [len(set.union(*(incidences[abs(a)] for a in row))) - 1 for row in rows]


def native(rng, q):
    # Use the coordinates only for generation. Discard them before recovery.
    centers = 11*q
    offset = centers + 18*q + 1
    native_rows = []
    for a in range(11):
        for b in range(q):
            for h in range(3):
                sites = [1+a*q+b] + [centers+1+(6*h+j)*q+(b+j*a)%q for j in range(6)]
                chain, offset = signed_chain(sites, offset)
                native_rows.extend(chain)
    labels = list(range(1,offset))
    rng.shuffle(labels)
    rows = [tuple(labels[abs(v)-1] * rng.choice((-1,1)) for v in row) for row in native_rows]
    rng.shuffle(rows)
    assert len({frozenset(map(abs, row)) for row in rows}) == len(rows)
    kept, wide, components = project(rows)
    assert len(wide) == 33*q and len(kept) == 29*q
    counts = Counter(abs(a) for row in wide for a in row)
    center_sites = {v for v, d in counts.items() if d == 3}
    boundary = {v for v,d in counts.items() if d == 11}
    assert len(center_sites) == 11*q and len(boundary) == 18*q
    stars = defaultdict(list)
    for row in wide:
        head, = [a for a in row if abs(a) in center_sites]
        direction = 1 if head > 0 else -1
        stars[abs(head)].append(tuple(a * direction for a in row if a != head))
    residual = [row for group in stars.values() for _, _, row in star_tables(group)]
    assert set(dependency_degrees(wide)) == {62}
    deg = max(dependency_degrees(residual))
    assert deg <= 252 and all(len({abs(a) for a in row}) == 12 for row in residual)
    x = Fraction(1, 253)
    assert 2 * Fraction(1, 2048) < x*(1-x)**252
    assert (Fraction(62, 63)**62)/63 < Fraction(1, 64)
    high = {v:rng.randrange(2) for v in boundary}
    # Start from a guaranteed initial violation to exercise actual resampling.
    for a in residual[0]:
        high[abs(a)] = int(a<0)
    steps = 0
    while bad := next((row for row in residual if not passes(row, high)), None):
        for v in bad:
            high[abs(v)] = rng.randrange(2)
        steps += 1
        assert steps < 10000
    for v, group in stars.items():
        c = demand_counts(group, high)
        assert not c[0] or not c[1]
        high[v] = int(c[0] > c[1])
    full = lift(components, high)
    assert all(passes(row, full) for row in rows)
    assert len(rows) - len(full) == 4*q

    # Independently compute the GF(2) rank lost to local common complements:
    # a hidden vector of regional phases is a choice per connectivity component.
    neighbor = defaultdict(set)
    for v, group in stars.items():
        for ls in group:
            for a in ls:
                neighbor[abs(a)].add(v)
    seen = {next(iter(stars))}
    stack = list(seen)
    while stack:
        v = stack.pop()
        for ls in stars[v]:
            for a in ls:
                for other in neighbor[abs(a)] - seen:
                    seen.add(other)
                    stack.append(other)
    assert len(seen) == centers
    rank = sum(len(blocks)-1 for blocks in neighbor.values()) - (len(seen)-1)
    assert rank == 169*q+1
    print(f"{len(rows)} native clauses, {len(full)} sites, {len(stars)} recovered stars, "
          f"{steps} resamplings, residual rank {rank}, projected maximum event degree {deg}")


if __name__ == '__main__':
    rng = Random(1616)
    print(f"{loss_controls(rng)} signed boundary assignments and {budgets()} omission graphs checked")
    native(rng, 13)
    print(f"{affine_controls(rng)} affine conditional-mean pin steps checked")
