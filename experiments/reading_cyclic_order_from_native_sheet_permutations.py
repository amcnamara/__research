"""Recover narrow sheet orders after private renumbering and optimize native loss."""

from collections import Counter, defaultdict, deque
from itertools import combinations
from math import factorial
from random import Random

from the_sixteen_type_template_for_three_ternary_charts import PERMS, make_template


def inverse(p):
    result = [0] * len(p)
    for i, x in enumerate(p):
        result[x] = i
    return tuple(result)


def compose(p, q):
    return tuple(p[x] for x in q)


def group_size(generators, n):
    identity = tuple(range(n))
    seen, todo = {identity}, [identity]
    while todo:
        p = todo.pop()
        for g in generators:
            h = compose(g, p)
            if h not in seen:
                seen.add(h)
                todo.append(h)
    return len(seen)


def root_permutations(rows, incidence, avoid, n):
    # Use a template-only tree. The ignored edges are from the union of the
    # two finite printed constructions, independent of all sheet labels.
    nsites = max(i for row in rows for i, _ in row) + 1
    graph = defaultdict(list)
    for e, p in incidence.items():
        c, i = e
        if e not in avoid:
            graph[nsites + c].append((i, p))
            graph[i].append((nsites + c, inverse(p)))
    transport = {0: tuple(range(n))}
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v, p in graph[u]:
            if v not in transport:
                transport[v] = compose(p, transport[u])
                queue.append(v)
    assert len(transport) == len(rows) + nsites
    return {(c, i): compose(inverse(transport[i]), compose(p, transport[nsites + c]))
            for (c, i), p in incidence.items()}


def best_cycle(perms, n):
    best = None
    for g in set(perms.values()):
        order = [0]
        while g[order[-1]] != 0:
            order.append(g[order[-1]])
        if len(order) != n:
            continue
        index = inverse(order)
        width = max(min((index[p[x]] - index[x]) % n, (index[x] - index[p[x]]) % n)
                    for p in set(perms.values()) for x in range(n))
        if best is None or width < best[0]:
            best = width, index
    assert best is not None
    return best


def frontier_minimum(n, factors):
    """Exact sweep retaining all assigned variables still needed by a factor."""
    ends = [[] for _ in range(n)]
    last = list(range(n))
    for scope, cost in factors:
        end = max(scope)
        ends[end].append(cost)
        for i in scope:
            last[i] = max(last[i], end)
    forget = [0] * n
    for i, end in enumerate(last):
        forget[end] |= 1 << i
    states = {0: (0, 0)}
    peak = 1
    for i in range(n):
        updated = {}
        for live, (old, witness) in states.items():
            for bit in (0, 1 << i):
                mask = live | bit
                value = old + sum(cost(mask) for cost in ends[i])
                key = mask & ~forget[i]
                if key not in updated or value < updated[key][0]:
                    updated[key] = value, witness | bit
        states = updated
        peak = max(peak, len(states))
    assert states.keys() == {0}
    value, witness = states[0]
    return value, witness, peak


def signed_spin_value(word, i):
    return 1 - 2 * ((word >> i) & 1)


def raw_loss(rows, word):
    return sum(len({s * signed_spin_value(word, i) for i, s in row}) == 1 for row in rows)


def check_sweep():
    rng = Random(67505)
    for n in (6, 9, 12):
        for _ in range(6):
            rows = [tuple((i, rng.choice((1, -1))) for i in rng.sample(range(n), 3))
                    for _ in range(2*n)]
            factors = [(tuple(i for i, _ in row), lambda mask, row=row: raw_loss([row], mask))
                       for row in rows]
            obtained, word, _ = frontier_minimum(n, factors)
            assert raw_loss(rows, word) == obtained == min(raw_loss(rows, x) for x in range(1 << n))


def optimized_control(rows, n, per_sheet):
    # On these fixtures all nonzero quadratic couplings touch ray one. Sum
    # out the other sites exactly so the actual 16-type sweep stays small.
    J = Counter()
    for row in rows:
        for (i, a), (j, b) in combinations(row, 2):
            J[tuple(sorted((i, j)))] += a*b
    J = {pair: weight for pair, weight in J.items() if weight}
    small_index = {i: 4 * (i // per_sheet) + (i % per_sheet)
                   for i in range(n * per_sheet) if i % per_sheet < 4}
    by_free = defaultdict(list)
    for (i, j), weight in J.items():
        if j in small_index:
            i, j = j, i
        assert i in small_index and j not in small_index
        by_free[j].append((small_index[i], weight))

    def field(edges, word):
        return sum(weight * signed_spin_value(word, k) for k, weight in edges)

    factors = [(tuple(k for k, _ in edges), lambda word, edges=edges: -abs(field(edges, word)))
               for edges in by_free.values()]
    val, small_word, peak = frontier_minimum(4*n, factors)
    word = sum(1 << i for i, j in small_index.items() if (small_word >> j) & 1)
    word += sum(1 << i for i, edges in by_free.items() if field(edges, small_word) > 0)
    actual = raw_loss(rows, word)
    assert 4 * actual == len(rows) + val
    return actual, peak


def primitive_pair(n):
    template = make_template()
    rows = [row for faces in template.values() for row in faces]
    cut = [(c, i) for c, row in enumerate(rows) for i, _ in row]
    first = PERMS[0]
    second = next(p for p in PERMS if p != first and p[0] == first[0])
    c_swap = {rows.index(row) for row in template[first] if any(i == 0 for i, _ in row)}
    s_swap = {rows.index(row) for row in template[second] if any(i == 0 for i, _ in row)}
    cycle = tuple((j+1) % n for j in range(n))
    swap = tuple([1, 0, *range(2, n)])
    identity = tuple(range(n))
    maps = [{e: identity for e in cut} for _ in (0, 1)]
    for c, row in enumerate(rows):
        if all(s == 1 for _, s in row):
            maps[0][c, row[0][0]] = cycle
    mixed = next(c for c, row in enumerate(rows) if [i // 4 for i, _ in row] == [0, 1, 2])
    maps[0][mixed, rows[mixed][0][0]] = swap
    for cs, p in ((c_swap, cycle), (s_swap, swap)):
        for c in cs:
            maps[1][c, 0] = p
    avoid = {e for e in cut if any(f[e] != identity for f in maps)}
    rng = Random(67271 + n)
    out = []
    for f in maps:
        labels = [rng.sample(range(n), n) for _ in range(16 + len(rows))]
        scrambled = {(c, i): compose(labels[i], compose(p, inverse(labels[16+c])))
                     for (c, i), p in f.items()}
        recovered = root_permutations(rows, scrambled, avoid, n)
        b, pos = best_cycle(recovered, n)
        assert b == 1
        if n <= 6:
            assert group_size(set(recovered.values()), n) == factorial(n)
        native = [tuple((16 * pos[recovered[c, i][j]] + i, sign) for i, sign in row)
                  for c, row in enumerate(rows) for j in range(n)]
        best, peak = optimized_control(native, n, 16)
        out.append((best, peak))
    assert [x for x, _ in out] == [0, 24*n]
    return max(peak for _, peak in out)


if __name__ == "__main__":
    check_sweep()
    print("18 signed sweep optima and recovered words verified by exhaustive native search.")
    for sheets in (4, 6, 12, 32):
        peak = primitive_pair(sheets)
        print(f"{sheets} scrambled sheets: width 1, exact native optima 0 and {24*sheets},"
              f" peak {peak} reduced frontier states.")
