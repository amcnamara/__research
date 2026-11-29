"""Check exact distances and colored neighborhoods on literal graphs of the two printers."""

from collections import Counter, deque
from itertools import chain, product

from check_sat_loss_at_five_row_junctions import print_native


def literal_graph(clauses, decorated):
    anchor, last, blocks = print_native(clauses, decorated)
    graph = {lit: {-lit} for v in range(1, last+1) for lit in (v, -v)}
    for node, row in enumerate(chain.from_iterable(blocks), start=last+1):
        graph[node] = set(row)
        for lit in row:
            graph[lit].add(node)
    return anchor, last, graph


def distances(graph, root, radius=None):
    distance = {root: 0}
    waiting = deque([root])
    while waiting:
        node = waiting.popleft()
        if distance[node] == radius:
            continue
        for other in graph[node]:
            if other not in distance:
                distance[other] = distance[node]+1
                waiting.append(other)
    return distance


def signed_distances(decorated):
    polarities = tuple(product((1, -1), repeat=3))
    first = [tuple(s*i for i, s in enumerate(bits, start=1)) for bits in polarities]
    second = [tuple(s*i for i, s in enumerate(bits, start=4)) for bits in polarities]
    vertices = 0
    for one in first:
        for clauses in [(one,), *((one, two) for two in second)]:
            anchor, _, graph = literal_graph(clauses, decorated)
            for root in (anchor, -anchor):
                d = distances(graph, root)
                assert len(d) == len(graph) and max(d.values()) == 7
            diameter = max(max(distances(graph, node).values()) for node in graph)
            assert diameter == (12 if len(clauses) == 1 else 14)
            vertices += len(graph)
    return vertices


def remove_anchor(clauses, decorated):
    anchor, last, full = literal_graph(clauses, decorated)
    degree = max(map(len, full.values()))
    assert {node for node, edges in full.items() if len(edges) == degree} == {anchor, -anchor}
    graph = {}
    colors = {}
    for node, edges in full.items():
        if abs(node) == anchor:
            continue
        graph[node] = edges - {anchor, -anchor}
        # The graph has two vertex colors (literal/clause) before deletion.
        colors[node] = node > last, anchor in edges, -anchor in edges
    restored = {node: set(neighbors) for node, neighbors in graph.items()}
    restored[anchor] = {-anchor}
    restored[-anchor] = {anchor}
    for node, (_, positive, negative) in colors.items():
        for endpoint, adjacent in ((anchor, positive), (-anchor, negative)):
            if adjacent:
                restored[node].add(endpoint)
                restored[endpoint].add(node)
    assert restored == full
    return anchor, last, graph, colors, degree


def components(graph):
    unseen = set(graph)
    sizes = []
    while unseen:
        block = distances(graph, next(iter(unseen)))
        sizes.append(len(block))
        unseen.difference_update(block)
    return sorted(sizes)


def cycle_clauses(length, period):
    return [(i+1, (i//period)*period + (i+1) % period + 1, length+i+1)
            for i in range(length)]


def cycle_balls(m, radius, decorated):
    assert 0 < 2*radius < m
    length = 2*m
    a, last, long_graph, long_colors, degree = remove_anchor(cycle_clauses(length, length), decorated)
    b, end, short_graph, short_colors, other_degree = remove_anchor(cycle_clauses(length, m), decorated)
    assert (a, last, degree) == (b, end, other_degree)
    expected_size = len(long_graph)
    assert components(long_graph) == [expected_size]
    assert components(short_graph) == [expected_size//2]*2

    # Read native node addresses back in actual printer order. Keep the
    # coordinate inside its block and replace only the old block index.
    private_size, rem = divmod(last-a, length)
    clause_size, rem2 = divmod(sum(node > last for node in long_graph), length)
    assert rem == rem2 == 0
    def address(node):
        absolute = abs(node)
        if node > last:
            group_start, stride = last+1, clause_size
        elif absolute > a:
            group_start, stride = a+1, private_size
        elif absolute > length:
            group_start, stride = length+1, 1
        else:
            group_start, stride = 1, 1
        block, offset = divmod(absolute-group_start, stride)
        return block, group_start, stride, offset, (-1 if node < 0 else 1)

    layout = {node: address(node) for node in long_graph}
    role = {node: position[1:] for node, position in layout.items()}
    neighbor_types = {}
    for graph, colors in ((long_graph, long_colors), (short_graph, short_colors)):
        for node, neighbors in graph.items():
            assert len(neighbors) + sum(colors[node][1:]) <= 7
            profile = colors[node], Counter(role[v] for v in neighbors)
            assert neighbor_types.setdefault(role[node], profile) == profile
    assert len(role) == len(short_graph)
    visits = Counter()
    for root in long_graph:
        root_block = layout[root][0]
        sheet = root_block//m
        left = distances(long_graph, root, radius)
        right = distances(short_graph, root, radius)
        projection = {}
        for node in left:
            i, start, stride, offset, sign = layout[node]
            target = sign*(start+(sheet*m+i%m)*stride+offset)
            projection[node] = target
        assert projection[root] == root
        assert len(left) == len(right) and set(projection.values()) == set(right)
        for node, target in projection.items():
            assert (left[node], long_colors[node]) == (right[target], short_colors[target])
            assert {projection[v] for v in long_graph[node] if v in left} == short_graph[target] & right.keys()
        visits.update(roots=1, vertices=len(left))
    return dict(visits), degree, len(neighbor_types)


if __name__ == "__main__":
    for mode in (False, True):
        print("decorated", mode, "vertices of the 72 signed distance controls", signed_distances(mode))
        for m, radius in ((5, 2), (9, 4), (15, 7)):
            print("cycle half-length, radius, rooted checks, anchor degree, ordinary roles",
                  m, radius, *cycle_balls(m, radius, mode), flush=True)
