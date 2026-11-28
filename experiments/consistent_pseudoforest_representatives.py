"""Exact weighted row selection after signed NAE contractions, with native checks."""

from collections import Counter
from itertools import combinations, product
from random import Random

from fano_ternary_component_decoder import weighted_heads
from prefix_forest_repair import forest_repair
from quotient_matching_loss_budget import Quotient, native_cost, proper_linear
from selecting_opposite_pairs_by_clause_matching import extend_heads


def word_bits(row, word):
    return [((word >> v) & 1) ^ (s < 0) for v, s in row]


def verify(rows, weights, result):
    """Check the returned bit word and the distinct oriented row representatives."""
    score, word, heads = result
    assert len(set(heads.values())) == len(heads)
    assert score == sum(weights[j] for j in heads)
    for j, head in heads.items():
        row = rows[j]
        assert head in dict(row) and len(set(word_bits(row, word))) == 2


def sweep(rows, weights):
    """Maximize represented weight in the given row order. Return score, word and heads.

    Bits 0 and 1 of each frontier digit encode the site spin and whether it
    already heads a row. A vanished site has no later occurrence.
    """
    if len(rows) != len(weights) or any(w < 0 for w in weights):
        raise ValueError("one nonnegative weight per row is required")
    last = {}
    for j, row in enumerate(rows):
        if len(row) not in (2, 3) or len(dict(row)) != len(row):
            raise ValueError("expected two or three distinct sites per simplified row")
        for site, sign in row:
            if site < 0 or sign not in (-1, 1):
                raise ValueError("invalid signed site")
            last[site] = j

    frontier, scores, history = (), {(): 0}, []
    for j, row in enumerate(rows):
        sites = tuple(v for v, _ in row)
        fresh = tuple(v for v in sites if v not in frontier)
        bag = frontier + fresh
        where = {v: i for i, v in enumerate(bag)}
        keep = tuple(i for i, v in enumerate(bag) if last[v] > j)
        next_scores, parents = {}, {}
        for start, score in scores.items():
            for spins in product(range(2), repeat=len(fresh)):
                state = start + spins
                literals = {(state[where[v]] & 1) ^ (s < 0) for v, s in row}
                options = [None]
                if len(literals) == 2:
                    options.extend(v for v in sites if state[where[v]] < 2)
                for head in options:
                    successor = tuple(state[i] | (2 if bag[i] == head else 0) for i in keep)
                    new_score = score + (weights[j] if head is not None else 0)
                    if successor not in next_scores or new_score > next_scores[successor]:
                        next_scores[successor] = new_score
                        parents[successor] = start, spins, head
        history.append((fresh, parents))
        scores, frontier = next_scores, tuple(bag[i] for i in keep)

    state, word, heads = (), 0, {}
    for j in reversed(range(len(rows))):
        fresh, parents = history[j]
        state, spins, head = parents[state]
        word |= sum(bit << v for bit, v in zip(spins, fresh))
        if head is not None:
            heads[j] = head
    result = scores[()], word, heads
    verify(rows, weights, result)
    return result


def basis_optimum(rows, weights):
    """Enumerate transversal bases and optimize the satisfied subfamily in each.

    The finite checker in extend_heads uses DFS on tiny SCCs. The polynomial
    fixed-deficiency theorem calls even-directed-circuit detection in its place.
    """
    rank = len(weighted_heads(rows, [1] * len(rows)))
    n = 1 + max((v for row in rows for v, _ in row), default=-1)
    best = (0, 0, {})
    for basis in combinations(range(len(rows)), rank):
        chosen = [rows[j] for j in basis]
        costs = [weights[j] for j in basis]
        heads = weighted_heads(chosen, costs)
        if len(heads) != rank:
            continue
        _, pairs, roots = extend_heads(chosen, costs, n, heads)
        word = sum((roots[v][1] < 0) << v for v in range(n))
        selected = {basis[j]: u for j, (u, _) in pairs.items()}
        score = sum(weights[j] for j in selected)
        if score > best[0]:
            best = score, word, selected
    verify(rows, weights, best)
    return best


def binary_uniform(rows):
    """Maximum number of signed binary rows on an arbitrary undirected multigraph."""
    if any(len(row) != 2 or row[0][0] == row[1][0] for row in rows):
        raise ValueError("expected binary rows on distinct sites")
    adj = {}
    signs = []
    for j, ((u, a), (v, b)) in enumerate(rows):
        adj.setdefault(u, []).append((v, j))
        adj.setdefault(v, []).append((u, j))
        signs.append(-a * b)

    chosen, seen = [], set()
    for root in adj:
        if root in seen:
            continue
        parent = {root: None}
        tree, edges, stack = set(), set(), [root]
        while stack:
            v = stack.pop()
            for u, j in adj[v]:
                edges.add(j)
                if u not in parent:
                    parent[u] = (v, j)
                    tree.add(j)
                    stack.append(u)
        seen.update(parent)
        used_by, cycle = {}, set()
        for j in sorted(edges - tree):
            path = {j}
            for v, _ in rows[j]:
                while parent[v] is not None:
                    v, edge = parent[v]
                    path.symmetric_difference_update((edge,))
            sign = 1
            for edge in path:
                sign *= signs[edge]
            if sign == 1:
                cycle = path
                break
            common = next((used_by[edge] for edge in path if edge in used_by), None)
            if common is not None:
                cycle = path ^ common
                break
            used_by.update((edge, path) for edge in path)
        if not cycle:
            chosen.extend(sorted(tree))
            continue
        chosen.extend(sorted(cycle))
        reached = {v for j in cycle for v, _ in rows[j]}
        stack = list(reached)
        while stack:
            v = stack.pop()
            for u, j in adj[v]:
                if u not in reached:
                    reached.add(u)
                    chosen.append(j)
                    stack.append(u)

    forest = {}
    for j in chosen:
        (u, _), (v, _) = rows[j]
        forest.setdefault(u, []).append((v, signs[j]))
        forest.setdefault(v, []).append((u, signs[j]))
    spin = {}
    for root in forest:
        if root in spin:
            continue
        spin[root], stack = 1, [root]
        while stack:
            v = stack.pop()
            for u, s in forest[v]:
                if u not in spin:
                    spin[u] = spin[v] * s
                    stack.append(u)
                assert spin[u] == spin[v] * s
    heads = weighted_heads([rows[j] for j in chosen], [1]*len(chosen))
    assert len(heads) == len(chosen)
    word = sum((value < 0) << v for v, value in spin.items())
    result = len(chosen), word, {chosen[j]: v for v, j in heads.items()}
    verify(rows, [1]*len(rows), result)
    return result


def literal_optimum(rows, weights):
    """Independent exhaustive word score followed by a maximum-weight matching."""
    n = 1 + max((v for row in rows for v, _ in row), default=-1)
    best = 0
    for word in range(1 << max(0, n - 1)):
        passing = [j for j, row in enumerate(rows) if len(set(word_bits(row, word))) == 2]
        costs = [weights[j] for j in passing]
        heads = weighted_heads([rows[j] for j in passing], costs)
        best = max(best, sum(costs[j] for j in heads.values()))
    return best


def pair_feasible(rows):
    """Enumerate actual opposed-pair representatives, checking all cycles and sizes."""
    options = [list(combinations(row, 2)) for row in rows]
    for pairs in product(*options):
        graph = {}
        for (v, a), (u, b) in pairs:
            sign = -a * b
            graph.setdefault(v, []).append((u, sign))
            graph.setdefault(u, []).append((v, sign))
        spin = {}
        valid = True
        for root in graph:
            if root in spin:
                continue
            spin[root] = 1
            stack, vertices, degree = [root], 0, 0
            while stack:
                v = stack.pop()
                vertices += 1
                degree += len(graph[v])
                for u, sign in graph[v]:
                    if u not in spin:
                        spin[u] = sign * spin[v]
                        stack.append(u)
                    elif spin[u] != sign * spin[v]:
                        valid = False
            if degree > 2 * vertices:
                valid = False
        if valid:
            return True
    return False


def printed_chain(k):
    """Fresh work slots and two equality guards per consecutive copy pair."""
    raw, work_costs = [], []
    for i in range(k):
        u, v = 3 * i, 3 * i + 1
        for sign, price in ((0, 3), (1, 2), (1, 2)):
            raw.append(((u, 0), (v, sign), (v, sign)))
            work_costs.append(price)
        if i + 1 < k:
            raw.append(((v, 0), (3 * i + 3, 0), (3 * i + 2, 0)))
            work_costs.append(1)
    rows, copies = [], {}
    for raw_row in raw:
        work = []
        for site, sign in raw_row:
            occurrence = 3 * len(rows) + len(work)
            work.append((occurrence, sign))
            copies.setdefault(site, []).append(occurrence)
        rows.append(tuple(work))
    prices = list(work_costs)
    prefix = []
    fresh = 3 * len(rows)
    for sites in copies.values():
        for a, b in zip(sites, sites[1:]):
            mid = fresh
            fresh += 1
            for left, right in ((a, mid), (mid, b)):
                prefix.append((len(rows), 0, 1))
                rows.append(((left, 0), (right, 1), (fresh, 0)))
                prices.append(1)
                fresh += 1
    return rows, prices, prefix


def finite_controls():
    rng = Random(740813)
    cases = subset_checks = 0
    for _ in range(220):
        n = rng.randrange(3, 7)
        rows = [
            tuple((v, rng.choice((-1, 1))) for v in rng.sample(range(n), rng.choice((2, 3))))
            for _ in range(rng.randrange(1, 8))
        ]
        weights = [rng.randrange(8) for _ in rows]
        expected = literal_optimum(rows, weights)
        assert expected == basis_optimum(rows, weights)[0] == sweep(rows, weights)[0]
        cases += 1
        for mask in range(1 << len(rows)):
            chosen = [row for j, row in enumerate(rows) if (mask >> j) & 1]
            assert pair_feasible(chosen) == (literal_optimum(chosen, [1] * len(chosen)) == len(chosen))
            subset_checks += 1
    conflict = [((0, 1), (1, 1)), ((0, 1), (1, -1)), ((0, 1), (1, -1))]
    assert pair_feasible(conflict[:1]) and pair_feasible(conflict[1:])
    assert not any(pair_feasible([conflict[0], e]) for e in conflict[1:])
    assert sweep(conflict, [3, 2, 2])[0] == 4
    return cases, subset_checks


def native_controls():
    traces = 0
    for k in (1, 2, 3, 5, 8, 15, 31, 64):
        rows, weights, prefix = printed_chain(k)
        assert proper_linear(rows)
        assert max(Counter(v for row in rows for v, _ in row).values()) <= 3
        q = Quotient(rows, prefix)
        assert not q.forced and q.live == list(range(4*k - 1))
        score, bits, _ = sweep(q.quotient_rows, [weights[j] for j in q.live])
        assert score == 5*k - 1
        joint = sum((((bits >> root) & 1) ^ q.offset[v]) << v for v, root in enumerate(q.root))
        forest, omitted = forest_repair(rows, prefix, weights=weights)
        assert q.compatible(joint) and q.compatible(forest)
        assert sum(weights[j] for j in q.live if j not in omitted) == 4*k - 1
        assert native_cost(rows, weights, joint) == 3*k and native_cost(rows, weights, forest) == 4*k
        assert native_cost(rows, [1]*len(rows), joint) == k
        assert native_cost(rows, [1]*len(rows), forest) == 2*k
        traces += 2*len(rows)
    return traces


def binary_and_portfolio_controls():
    random = Random(38061)
    binary_cases = 0
    for n in range(2, 9):
        for _ in range(85):
            rows = [tuple((v, random.choice((-1, 1))) for v in random.sample(range(n), 2))
                    for _ in range(random.randrange(1, 2*n + 2))]
            assert binary_uniform(rows)[0] == literal_optimum(rows, [1] * len(rows))
            binary_cases += 1

    # Rank-two restrictions of all safe matroids on one cell, and all fixed
    # matchable row sets. Test their upper value for either choice of prizes.
    restrictions = []
    for family in range(256):
        sets = {s for s in range(8) if (family >> s) & 1}
        if 0 not in sets or not sets <= {0, 1, 2, 4, 6}:
            continue
        if any((s ^ bit) not in sets for s in sets for bit in (1, 2, 4) if s & bit):
            continue
        if any(not any((a | bit) in sets for bit in (1, 2, 4) if (b & ~a) & bit)
               for a in sets for b in sets if a.bit_count() < b.bit_count()):
            continue
        restrictions.append(sets)
    for basis in range(7):
        restrictions.append({s for s in (0, 1, 2, 4, 6) if s & ~basis == 0})
    for sets in restrictions:
        prefers_single = 1 in sets
        v_single = max(2 * bool(s & 1) for s in sets)
        v_double = max((s & 6).bit_count() for s in sets)
        assert v_single <= 2 - int(not prefers_single)
        assert v_double <= 2 - int(prefers_single)
        assert (v_single, v_double) != (2, 2)
    return binary_cases, len(restrictions)


def native_orientation_controls():
    count = 0
    for n in (3, 4, 5):
        all_edges = list(combinations(range(n), 2))
        for omit in range(len(all_edges) + 1):
            graph = all_edges[:omit] + all_edges[omit+1:]
            private = [((i, 1), (n+i, -1)) for i in range(n) for _ in range(2)]
            native = [((u, 1), (v, 1)) for u, v in graph]
            rows = private + native
            weights = [2]*len(private) + [1]*len(native)
            score, _, heads = sweep(rows, weights)
            assert score == 4*n and set(heads) == set(range(2*n))
            for word in range(1 << n):
                lift = word | (word << n)
                missed = sum(len(set(word_bits(row, lift))) == 1 for row in rows)
                cut = sum(((word >> u) ^ (word >> v)) & 1 for u, v in graph)
                assert missed == len(graph) - cut
                count += 1
    return count


if __name__ == "__main__":
    cases, checks = finite_controls()
    print(f"{cases} exact weighted solver comparisons; {checks} direct pair-system membership checks.")
    print(f"{native_controls()} printed row scores through both lifts, up to 64 connected cells.")
    binary, restrictions = binary_and_portfolio_controls()
    print(f"{binary} unrestricted unit-binary graph comparisons; {restrictions} local portfolio restrictions.")
    print(f"{native_orientation_controls()} native cut costs among optimal-certificate orientations.")
