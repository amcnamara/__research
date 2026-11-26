"""Check the parity-labelled matching step in the cographic shore recurrence."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from cographic_local_normals import EVEN


def matching_parities(graph):
    """Exact tiny matching oracle, including parallel edges with different labels."""
    @lru_cache(None)
    def visit(vertices):
        if not vertices:
            return frozenset([0])
        u = (vertices & -vertices).bit_length() - 1
        ans = set()
        for v, bit in graph[u]:
            if vertices >> v & 1:
                for other in visit(vertices ^ (1 << u) ^ (1 << v)):
                    ans.add(bit ^ other)
        return frozenset(ans)
    return visit((1 << len(graph)) - 1)


def check_piece(edges, children, pins, costs):
    """One- or two-ended labelled physical edges. None denotes an ordinary node."""
    graph = []

    def vertex():
        graph.append([])
        return len(graph) - 1

    def link(u, v, price=0):
        graph[u].append((v, price))
        graph[v].append((u, price))

    terminals = [[] for _ in children]
    edge_terminals = []
    price = {}
    flip = {}
    for edge, ends in enumerate(edges):
        incidences = []
        for endpoint in ends:
            h = vertex()
            incidences.append(h)
            terminals[endpoint].append(h)
            price[h] = 0
            flip[h] = 0
        if len(ends) == 2:
            price[incidences[0]] = costs >> edge & 1
        edge_terminals.append(incidences)

    constant = 0
    for incidence, table in zip(terminals, children):
        if table is None:
            for u, v in combinations(incidence, 2):
                link(u, v, price[u] ^ price[v])
            continue
        if not table:
            return set()
        assert len(incidence) == 3
        rigid = next((state for state, available in table.items() if len(available) == 1), None)
        base = rigid if rigid is not None else min(table)
        base_parity = next(iter(table[base])) if rigid is not None else 0
        constant ^= base_parity
        if rigid is None:
            p, q = vertex(), vertex()
            link(p, q)
            link(p, q, 1)
        for i, h in enumerate(incidence):
            flip[h] = base >> i & 1
        for state, available in table.items():
            if state == base:
                continue
            u, v = [h for i, h in enumerate(incidence) if (state ^ base) >> i & 1]
            for value in available if rigid is not None else (0,):
                link(u, v, base_parity ^ value ^ price[u] ^ price[v])

    for edge, incidence in enumerate(edge_terminals):
        for h in incidence:
            constant ^= price[h] & flip[h]
        if edge in pins:
            for h in incidence:
                if pins[edge] == flip[h]:
                    link(h, vertex())
        elif len(incidence) == 2:
            u, v = incidence
            if flip[u] == flip[v]:
                link(u, v)
            else:
                middle = vertex()
                link(u, middle)
                link(middle, v)
        else:
            raise AssertionError("Boundary edge needs a pinned value")
    return {bit ^ constant for bit in matching_parities(graph)}


def enumerate_piece(edges, children, pins, costs):
    incident = [[i for i, ends in enumerate(edges) if u in ends]
                for u in range(len(children))]
    interior = sum(1 << i for i, ends in enumerate(edges) if len(ends) == 2)
    answer = set()
    for word in range(1 << len(edges)):
        if any(word >> i & 1 != bit for i, bit in pins.items()):
            continue
        values = {(word & costs & interior).bit_count() % 2}
        for indices, table in zip(incident, children):
            mask = sum(((word >> e) & 1) << j for j, e in enumerate(indices))
            if table is None:
                if mask.bit_count() % 2:
                    values.clear()
            else:
                values = {earlier ^ local for earlier in values for local in table.get(mask, ())}
        answer.update(values)
    return answer


def table(code):
    return {state: {p for p in (0, 1) if code >> (2 * i + p) & 1}
            for i, state in enumerate(EVEN) if code >> (2 * i) & 3}


def optimal_face_parities(n, tight_edges, blossoms):
    """Run the exposed-vertex recurrence with a supplied feasible optimal dual."""
    root = frozenset(range(n))
    nodes = {frozenset([v]) for v in root} | set(blossoms)
    table = {}
    for region in sorted(nodes | {root}, key=len):
        if len(region) == 1:
            v, = region
            table[region] = {v: {0}}
            continue
        subsets = [node for node in nodes if node < region]
        children = [node for node in subsets if not any(node < larger for larger in subsets)]
        owner = {v: i for i, child in enumerate(children) for v in child}
        adjacency = [[] for _ in children]
        for u, v, label in tight_edges:
            if u not in region or v not in region:
                continue
            i, j = owner[u], owner[v]
            if i == j:
                continue
            for a in table[children[i]][u]:
                for b in table[children[j]][v]:
                    adjacency[i].append((j, label ^ a ^ b))
                    adjacency[j].append((i, label ^ a ^ b))
        if region == root:
            return matching_parities(adjacency)
        table[region] = {}
        for i, child in enumerate(children):
            graph = [[(w - (w > i), bit) for w, bit in edges if w != i]
                     for j, edges in enumerate(adjacency) if j != i]
            local = matching_parities(graph)
            for v in child:
                table[region][v] = {a ^ b for a in local for b in table[child][v]}


def enumerate_optimal_parities(n, edges):
    """Enumerate the minimum objective and its red parities on a small graph."""
    graph = [[] for _ in range(n)]
    for u, v, cost, label in edges:
        graph[u].append((v, cost, label))
        graph[v].append((u, cost, label))

    @lru_cache(None)
    def visit(vertices):
        if not vertices:
            return 0, {0}
        u = (vertices & -vertices).bit_length() - 1
        best, parities = float("inf"), set()
        for v, cost, label in graph[u]:
            if vertices >> v & 1:
                other, available = visit(vertices ^ (1 << u) ^ (1 << v))
                value = cost + other
                if value < best:
                    best, parities = value, set()
                if value == best:
                    parities.update(label ^ p for p in available)
        return best, parities
    return visit((1 << n) - 1)


def check_optimal_faces(rng):
    # Each planted odd interval is crossed exactly once by the canonical matching.
    layouts = [(4, []), (6, [(0, 3), (3, 6)]), (8, [(0, 3), (0, 5), (5, 8)]),
               (10, [(0, 3), (3, 6), (0, 7), (7, 10)]),
               (12, [(0, 3), (3, 6), (0, 7), (7, 10), (0, 11)])]
    count = 0
    for n, intervals in layouts:
        for _ in range(100):
            order = list(range(n))
            rng.shuffle(order)
            matched = {frozenset(order[i:i + 2]) for i in range(0, n, 2)}
            dual = {frozenset(order[i:j]): rng.randrange(1, 7) for i, j in intervals}
            potential = [rng.randrange(-6, 7) for _ in range(n)]
            edges, tight = [], []
            for u, v in combinations(range(n), 2):
                fixed = frozenset([u, v]) in matched
                if not fixed and rng.randrange(4) == 0:
                    continue
                slack = 0 if fixed or rng.randrange(4) else rng.randrange(1, 6)
                label = rng.randrange(2)
                cost = potential[u] + potential[v] + slack
                cost += sum(weight for region, weight in dual.items() if (u in region) != (v in region))
                edges.append((u, v, cost, label))
                if not slack:
                    tight.append((u, v, label))
            value, expected = enumerate_optimal_parities(n, edges)
            assert value == sum(potential) + sum(dual.values())
            assert optimal_face_parities(n, tight, dual) == expected
            count += 1
    return count


def check_weighted_wires(rng):
    """Compare every port/fixed-bit combination with the two-terminal cost table."""
    comparisons = 0
    for _ in range(65):
        costs = [rng.randint(-9, 9) for _ in range(2)]
        labels = [{b for b in (0, 1) if rng.randrange(2)} for _ in range(2)]
        for flips in product((0, 1), repeat=2):
            for internal in product((0, 1), repeat=2):
                edges = []
                count = 2
                ports = [0, 1]
                for i in (0, 1):
                    if internal[i]:
                        edges.append((i, count, 0, 0))
                        count += 1
                    if flips[i]:
                        edges.append((i, count, 0, 0))
                        ports[i] = count
                        count += 1
                v, w = count, count + 1
                for parity in labels[0]:
                    edges.append((ports[0], v, costs[0], parity))
                edges.append((ports[1], w, 0, 0))
                for parity in labels[1]:
                    edges.append((v, w, costs[1], parity))
                x, y = (internal[i] ^ flips[i] for i in (0, 1))
                expected = (costs[x], labels[x]) if x == y and labels[x] else (float('inf'), set())
                assert enumerate_optimal_parities(count + 2, edges) == expected
                comparisons += 1
    return comparisons


def main():
    count = 0
    for code in range(256):
        for state in range(8):
            pins = {j: state >> j & 1 for j in range(3)}
            args = ([(0,), (0,), (0,)], [table(code)], pins, 7)
            assert check_piece(*args) == enumerate_piece(*args)
            count += 1
    rng = Random(198756)
    layouts = [
        ([(0, 1)] * 3, (True, True)),
        ([(0, 1), (0, 1), (0,), (1,)], (True, True)),
        ([(0, 2), (0, 2), (0, 1), (1, 2), (1, 2), (2,)], (True, True, False)),
        (list(combinations(range(4), 2)), (True, False, True, True)),
        ([(0, 1)] * 3 + [(1, 2)] * 3 + [(1,)], (True, False, True)),
    ]
    for edges, is_child in layouts:
        for _ in range(600):
            children = [table(rng.randrange(256)) if yes else None for yes in is_child]
            pins = {i: rng.randrange(2) for i, ends in enumerate(edges)
                    if len(ends) == 1 or rng.randrange(5) == 0}
            args = (edges, children, pins, rng.randrange(1 << len(edges)))
            assert check_piece(*args) == enumerate_piece(*args)
            count += 1
    print(f"{count} boundary-table and joined-region parity comparisons passed")
    print(f"{check_optimal_faces(rng)} weighted optimal-face parity comparisons passed")
    print(f"{check_weighted_wires(rng)} weighted two-terminal cost and parity comparisons passed")


if __name__ == "__main__":
    main()
