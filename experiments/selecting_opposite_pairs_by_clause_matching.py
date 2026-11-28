"""Exact finite controls for the signed NAE clause-matching extension."""

from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations, product
from random import Random


def bad(row, word):
    return len({sgn * word[v] for v, sgn in row}) == 1


def loss(rows, costs, word):
    return sum(w for row, w in zip(rows, costs) if bad(row, word))


def core_and_heads(rows):
    site_to_row = {}

    def augment(c, seen):
        for v, _ in rows[c]:
            if v in seen:
                continue
            seen.add(v)
            if v not in site_to_row or augment(site_to_row[v], seen):
                site_to_row[v] = c
                return True
        return False

    for c in range(len(rows)):
        augment(c, set())
    core = set(range(len(rows))) - set(site_to_row.values())
    reached = set()
    queue = deque(core)
    while queue:
        c = queue.popleft()
        for v, _ in rows[c]:
            if v in reached:
                continue
            reached.add(v)
            assert v in site_to_row
            mate = site_to_row[v]
            if mate not in core:
                queue.append(mate)
                core.add(mate)
    return core, reached, {v: c for v, c in site_to_row.items() if v not in reached}


def arcs_for(rows, heads, n):
    arcs = [[] for _ in range(n)]
    for v, c in heads.items():
        head_sign = dict(rows[c])[v]
        arcs[v] = [(j, -sign * head_sign) for j, sign in rows[c] if j != v]
    return arcs


def reachable(arcs, v):
    seen = {v}
    stack = [v]
    while stack:
        for j, _ in arcs[stack.pop()]:
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return seen


def positive_cycle(arcs, group):
    # Finite control only. The theorem uses polynomial even-cycle detection.
    def visit(start, v, path, sign):
        for j, t in arcs[v]:
            if j == start and sign * t == 1:
                return path + [(v, j, t)]
            if j not in {start} | {b for _, b, _ in path}:
                found = visit(start, j, path + [(v, j, t)], sign * t)
                if found:
                    return found
        return None

    for v in sorted(group):
        found = visit(v, v, [], 1)
        if found:
            return found
    return None


def compile_section(rows, costs, n):
    core, pinned, heads = core_and_heads(rows)
    failed, marked, root = extend_heads(rows, costs, n, heads)
    assert set(marked) | failed | core == set(range(len(rows)))
    return core, pinned, failed, marked, root


def extend_heads(rows, costs, n, heads, cycle_test=positive_cycle):
    """Propagate signed copies from terminal cycles and from released or free heads."""
    arcs = arcs_for(rows, heads, n)
    reach = [reachable(arcs, v) for v in range(n)]
    groups = {frozenset(j for j in reach[v] if v in reach[j]) for v in range(n)}
    root = {}
    marked = {}
    failed = set()
    for group in groups:
        if any(j not in group for v in group for j, _ in arcs[v]):
            continue
        v = min(group)
        if v not in heads:
            root[v] = (v, 1)
            continue
        cycle = cycle_test(arcs, group)
        if not cycle:
            v = min(group, key=lambda site: (costs[heads[site]], site))
            failed.add(heads[v])
            root[v] = (v, 1)
            continue
        base = cycle[0][0]
        s = 1
        for v, j, t in cycle:
            root[v] = (base, s)
            marked[heads[v]] = (v, j)
            s *= t
        assert s == 1
    while len(root) < n:
        before = len(root)
        for v in range(n):
            if v in root:
                continue
            for j, t in arcs[v]:
                if j in root:
                    base, s = root[j]
                    root[v] = (base, s * t)
                    marked[heads[v]] = (v, j)
                    break
        assert len(root) > before
    assert set(marked) | failed == set(heads.values())
    return failed, marked, root


def check_instance(rows, costs, n):
    core, pinned, failed, marked, root = compile_section(rows, costs, n)
    pins = sorted(pinned)
    minimum = {}
    for word in product((-1, 1), repeat=n):
        pinword = tuple(word[i] for i in pins)
        total = loss(rows, costs, word)
        minimum[pinword] = min(minimum.get(pinword, total), total)
    for pinword, target in minimum.items():
        values = dict(zip(pins, pinword))
        word = [s * values.get(a, 1) for a, s in (root[i] for i in range(n))]
        assert loss(rows, costs, word) == target
        assert {i for i, row in enumerate(rows) if i not in core and bad(row, word)} == failed
        for i, (v, j) in marked.items():
            literals = {a: t * word[a] for a, t in rows[i]}
            assert literals[v] == -literals[j]
            k, = literals.keys() - {v, j}
            double = j if literals[k] == literals[v] else v
            assert sum(literals.values()) + literals[double] == 0
    return len(minimum), len(core), sum(costs[c] for c in failed)


def optimize_dag(rows, costs, heads, pins, n):
    """Minimize losses of the matched rows under given pin values."""
    arcs = arcs_for(rows, heads, n)
    assert all(j > v for v, edges in enumerate(arcs) for j, _ in edges)

    @cache
    def best(state):
        if not state:
            return 0
        (v, s), *tail = state
        if v not in heads:
            return best(tuple(tail))
        result = costs[heads[v]] + best(tuple(tail))
        for j, sign in arcs[v]:
            rest = dict(tail)
            wanted = s * sign
            if j in rest and rest[j] != wanted:
                continue
            rest[j] = wanted
            result = min(result, best(tuple(sorted(rest.items()))))
        return result

    return best(tuple(sorted(pins.items())))


def deterministic_examples():
    tetrahedron = [tuple((v, 1) for v in row) for row in combinations(range(4), 3)]
    poly = Counter()
    for perm in permutations(range(4)):
        powers = [0, 0, 0]
        for i, v in enumerate(perm):
            sites = [a for a, _ in tetrahedron[i]]
            if v not in sites:
                break
            powers[sites.index(v)] += 1
        else:
            inv = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
            poly[tuple(powers)] += (-1) ** inv
    # Tetrahedron rows in itertools order reverse the missing-site order.
    assert {k: v for k, v in poly.items() if v} == {
        (2, 1, 1): -1, (1, 2, 1): -1, (1, 1, 2): -1}
    assert sum(loss(tetrahedron, [1] * 4, x) == 0 for x in product((-1, 1), repeat=4)) == 6
    assert check_instance(tetrahedron, [4, 3, 2, 1], 4) == (1, 0, 0)
    fano = [tuple((v, 1) for v in (i, (i + 1) % 7, (i + 3) % 7)) for i in range(7)]
    assert check_instance(fano, [7, 4, 8, 2, 6, 9, 5], 7) == (1, 0, 2)

    core = [tuple(zip((0, 1, 2), (1, a, b))) for a, b in product((-1, 1), repeat=2)]
    extension = [((3, 1), (0, -1), (1, 1)), ((4, -1), (3, 1), (2, -1))]
    assert check_instance(core + extension, [8, 2, 5, 3, 7, 6], 5) == (8, 4, 0)
    # A disjoint bad SCC still charges exactly its fixed cheapest clause for every core word.
    shifted = [tuple((v + 5, t) for v, t in row) for row in fano]
    assert check_instance(core + extension + shifted, [8, 2, 5, 3, 7, 6] + list(range(3, 10)), 12) == (8, 4, 3)

    dense = [tuple((v, 1) for v in row) for row in combinations(range(5), 3)]
    assert check_instance(dense, [1] * 10, 5) == (32, 10, 0)


def main():
    deterministic_examples()
    rng = Random(37485)
    pinwords = 0
    matched = partial = 0
    for n in range(3, 9):
        for _ in range(70):
            rows = [tuple((v, rng.choice((-1, 1))) for v in rng.sample(range(n), 3))
                    for _ in range(rng.randrange(1, n + 4))]
            costs = [rng.randrange(1, 10) for _ in rows]
            count, core, _ = check_instance(rows, costs, n)
            pinwords += count
            matched += core == 0
            partial += 0 < core < len(rows)
    dag_checks = 0
    for n in range(4, 9):
        for _ in range(48):
            heads = {v: v for v in range(n - 2)}
            rows = [tuple((w, rng.choice((-1, 1))) for w in [v, *rng.sample(range(v + 1, n), 2)])
                    for v in heads]
            costs = [rng.randrange(1, 10) for _ in rows]
            pins = {v: rng.choice((-1, 1)) for v in rng.sample(range(n), rng.randrange(n + 1))}
            expected = min(loss(rows, costs, x) for x in product((-1, 1), repeat=n)
                           if all(x[v] == s for v, s in pins.items()))
            assert optimize_dag(rows, costs, heads, pins, n) == expected
            dag_checks += 1
    print(f"420 random weighted sources, {matched} fully matched, {partial} proper partial cores")
    print(f"{pinwords} core fibers and {dag_checks} arbitrary pinned DAG optima cross-checked")
    print("tetrahedron symbolic determinant, Fano costs, degree-four core and mixed basins passed")


if __name__ == "__main__":
    main()
