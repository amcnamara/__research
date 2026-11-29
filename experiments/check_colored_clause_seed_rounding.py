"""Exact finite-alphabet sign seeds on connected regular signed clause covers."""

from collections import Counter, deque
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from deterministic_local_hyperplanes_on_signed_clauses import ColoredShellForms
from learning_quaternary_witness_codes import _native_lift


def signed_cover(degree):
    """Build a cyclic incidence lift and retain the projection color of each seed."""
    rows = []
    if degree == 2:
        q = 7
        # Edges of a cubic lift of K3,3 are variable names; its stars are clauses.
        rows.extend(tuple(1+(3*u+v)*q+z for v in range(3))
                    for u in range(3) for z in range(q))
        rows.extend(tuple(1+(3*u+v)*q+(z-u*v) % q for u in range(3))
                    for v in range(3) for z in range(q))
    else:
        q = 3
        # Duads (K6 edges) and synthemes (perfect matchings) form GQ(2,2).
        duads = list(combinations(range(6), 2))
        matchings = [p for p in combinations(range(15), 3)
                     if len({v for i in p for v in duads[i]}) == 6]
        voltages = Random(981)
        for p in matchings:
            shifts = [voltages.randrange(q) for _ in p]
            rows.extend(tuple(1+i*q+(z+s) % q for i, s in zip(p, shifts))
                        for z in range(q))
    rng = Random(917 if degree == 2 else 921)
    rows = [tuple(v if rng.getrandbits(1) else -v for v in row) for row in rows]
    colors = {abs(v): (abs(v)-1)//q for row in rows for v in row}
    return rows, colors


def incidence_girth(rows, degree):
    names = sorted({abs(a) for row in rows for a in row})
    graph = {v: set() for v in names}
    for i, row in enumerate(rows, 1):
        graph[-i] = {abs(a) for a in row}
        assert len(graph[-i]) == 3
        for v in graph[-i]:
            graph[v].add(-i)
    assert all(len(graph[v]) == degree for v in names)
    girth = len(graph)+1
    for root in names:
        dist, parent = {root: 0}, {root: None}
        queue = deque([root])
        while queue:
            a = queue.popleft()
            for b in graph[a]:
                if b not in dist:
                    parent[b], dist[b] = a, dist[a]+1
                    queue.append(b)
                elif parent[a] != b:
                    girth = min(girth, 1+dist[a]+dist[b])
        assert len(dist) == len(graph)
    return girth


def filters(rows):
    adj = {abs(v): {} for row in rows for v in row}
    for row in rows:
        for l, r in combinations(row, 2):
            u, v = abs(l), abs(r)
            assert v not in adj[u]
            adj[u][v] = adj[v][u] = 1 if (l > 0) == (r > 0) else -1
    return adj


def greedy_colors(rows, adj):
    conflicts = {v: set() for v in adj}
    for row in rows:
        support = {v for lit in row for v in (abs(lit), *adj[abs(lit)])}
        for v in support:
            conflicts[v].update(support-{v})
    colors = {}
    for v in sorted(adj, key=lambda u: (-len(conflicts[u]), u)):
        used = {colors[u] for u in conflicts[v] if u in colors}
        colors[v] = next(c for c in range(len(used)+1) if c not in used)
    return colors


def clause_tests(rows, adj, colors):
    tests = []
    for row in rows:
        centers = {abs(v) for v in row}
        terms = []
        all_colors = []
        for lit in row:
            u, sign = abs(lit), 1 if lit > 0 else -1
            # In clause coordinates, the central neighbors have coefficient -1.
            outer = [(colors[v], sign*s) for v, s in adj[u].items() if v not in centers]
            terms.append((colors[u], sign, outer))
            all_colors.extend([colors[u], *(c for c, _ in outer)])
        assert len(set(all_colors)) == len(all_colors)
        tests.append(terms)
    return tests


@cache
def below(levels, n, threshold):
    return sum(sum(values) < threshold for values in product(levels, repeat=n))


def local_count(test, levels, fixed):
    """Number of failed assignments to the still-unset local seed colors."""
    inner, outer = [], []
    for c, sign, terms in test:
        inner.append((sign*fixed[c],) if c in fixed else levels)
        offset = sum(s*fixed[j] for j, s in terms if j in fixed)
        outer.append((sum(j not in fixed for j, _ in terms), offset))
    failures = 0
    for z in product(*inner):
        # 3z[i] minus the other two centers, minus its exterior signed seeds.
        failures += prod(below(levels, n, 4*z[i]-sum(z)-offset)
                         for i, (n, offset) in enumerate(outer))
    free = sum(c not in fixed for c, _, _ in test) + sum(n for n, _ in outer)
    return failures, free


def actual_word(adj, colors, values):
    packed = 0
    for u, row in adj.items():
        field = 3*values[colors[u]] - sum(s*values[colors[v]] for v, s in row.items())
        assert field % 2  # odd diagonal and even number of odd neighbor terms
        packed |= int(field < 0) << (u-1)
    return packed


def conditional_word(rows, adj, colors, levels, rate):
    tests = clause_tests(rows, adj, colors)
    keys = sorted(set(colors.values()))
    masks = literal_masks(rows)

    def total(fixed):
        free = len(keys)-len(fixed)
        return sum(n*len(levels)**(free-s) for test in tests
                   for n, s in (local_count(test, levels, fixed),))

    for test in tests:
        n, s = local_count(test, levels, {})
        assert Fraction(n, len(levels)**s) == rate
    mass = total({})
    fixed = {}
    for c in keys:
        children = [total(fixed | {c: x}) for x in levels]
        assert sum(children) == mass
        mass = min(children)
        fixed[c] = levels[children.index(mass)]
    actual = loss(masks, actual_word(adj, colors, fixed))
    assert actual == mass <= len(rows)*rate and 32*actual < 3*len(rows)
    return actual


def binary_bank(rows, adj, colors, rate):
    """Score every colored two-level output directly against every printed source row."""
    masks = literal_masks(rows)
    precomputed = []
    for u, row in adj.items():
        nbr = sum(1 << colors[v] for v in row)
        flipped = sum(1 << colors[v] for v, s in row.items() if s < 0)
        assert nbr.bit_count() == len(row)
        precomputed.append((u, colors[u], nbr, flipped, len(row)))
    misses = [0]*len(rows)
    histogram = Counter()
    keys = len(set(colors.values()))
    for signs in range(1 << keys):
        word = 0
        for u, col, nbr, flipped, degree in precomputed:
            signed_sum = 2*((signs ^ flipped) & nbr).bit_count()-degree
            field = 3*(2*((signs >> col) & 1)-1)-signed_sum
            word |= int(field < 0) << (u-1)
        lost = 0
        for j, (positive, negative) in enumerate(masks):
            bad = (word & positive) == 0 and (word & negative) == negative
            misses[j] += bad
            lost += bad
        histogram[lost] += 1
    assert all(Fraction(c, 1 << keys) == rate for c in misses)
    assert sum(histogram.values()) == 1 << keys
    return 1 << keys, min(histogram), sum(c for l, c in histogram.items() if 32*l < 3*len(rows))


def chamber_control(rows, adj, degree):
    model = ColoredShellForms(rows, degree, (Fraction(3, 2), Fraction(-1, 2)))
    assert model.shell == (3, -1)
    colors = {u: model.colors[u, 0, 0] for u in adj}
    clause_tests(rows, adj, colors)
    for u, neighbors in adj.items():
        expect = {colors[v]: -s for v, s in neighbors.items()}
        expect[colors[u]] = 3
        assert model.forms[u] == expect
    rng = Random(5904)
    masks = literal_masks(rows)
    for _ in range(32):
        direction = [rng.choice((-3, -1, 1, 3)) for _ in range(model.color_count)]
        result = model.word(direction)
        assert actual_word(adj, colors, direction) == sum(b << (v-1) for v, b in result.items())
    result = model.passing_word()
    assert set(result) == set(adj)
    raw = sum(b << (v-1) for v, b in result.items())
    actual = loss(masks, raw)
    assert 32*actual < 3*len(rows)
    native_tests = 0
    for decorated in (False, True):
        anchor, _, blocks = print_native(rows, decorated)
        native = literal_masks(row for block in blocks for row in block)
        for bit in (0, 1):
            full = _native_lift(blocks, rows, raw, anchor, bit, decorated)
            assert loss(native, full) == actual
            native_tests += len(native)
    return model.color_count, actual, native_tests


def main():
    for degree, rates in ((2, (Fraction(7,128), Fraction(1,32))),
                          (3, (Fraction(47,1024), Fraction(86515,2097152)))):
        rows, cover = signed_cover(degree)
        girth = incidence_girth(rows, degree)
        assert girth >= 8
        adj = filters(rows)
        masks = literal_masks(rows)
        constant_losses = loss(masks, 0), loss(masks, (1 << len(adj))-1)
        assert all(32*l >= 3*len(rows) for l in constant_losses)
        greedy = greedy_colors(rows, adj)
        outcomes = []
        for levels, rate in zip(((-1, 1), (-3, -1, 1, 3)), rates):
            assert rate < Fraction(3,32)
            outcomes.append(tuple(conditional_word(rows, adj, colors, levels, rate)
                                  for colors in (cover, greedy)))
        print("degree, clauses, names, girth, colors (cover/greedy), conditional losses, binary bank",
              degree, len(rows), len(adj), girth, len(set(cover.values())),
              len(set(greedy.values())), outcomes, binary_bank(rows, adj, cover, rates[0]), flush=True)
        print("constant losses, constructor colors/loss", constant_losses,
              chamber_control(rows, adj, degree), flush=True)


if __name__ == "__main__":
    main()
