"""Check edge-labelled template gluing, including an identification that requires a swap."""
from collections import Counter, deque
from random import Random


def adjacency(edges):
    graph = {}
    for u, v in edges:
        assert u != v
        assert v not in graph.setdefault(u, set())
        graph[u].add(v)
        graph.setdefault(v, set()).add(u)
    return graph


def ball(graph, root, radius):
    seen = {root}
    todo = deque([(root, 0)])
    while todo:
        u, d = todo.popleft()
        if d < radius:
            for v in graph.get(u, ()):
                if v not in seen:
                    seen.add(v)
                    todo.append((v, d + 1))
    return seen


def check_girth(edges, lower):
    graph = adjacency(edges)
    for u, v in edges:
        graph[u].remove(v)
        graph[v].remove(u)
        assert v not in ball(graph, u, lower - 2)
        graph[u].add(v)
        graph[v].add(u)


def glue(master, clouds, size, offsets, girth, rng, forced=False):
    # Negative vertex IDs belong to the new template until a pair is glued.
    vertices = [[-1 - s * size - i for i in range(size)] for s in range(2)]
    local_edges = [(vertices[0][i], vertices[1][(i + j) % size])
                   for i in range(size) for j in offsets]
    check_girth(local_edges, girth)
    mapping = {}
    saved = master.copy()  # Each edge keeps its batch of origin.

    def image():
        return [(mapping.get(u, u), mapping.get(v, v)) for u, v in local_edges]

    def current():
        return [edge for _, edge in saved] + image()

    swaps = direct = 0
    for side in (1, 0):
        new = vertices[side].copy()
        old = list(range(clouds[side] * size, (clouds[side] + 1) * size))
        if forced:
            order = ([1, 0] + list(range(2, size))) if side == 0 else list(range(size))
            new, old = [new[i] for i in order], [old[i] for i in order]
        else:
            rng.shuffle(new)
            rng.shuffle(old)
        while new:
            graph = adjacency(current())
            a, b = old[0], new[0]
            nearby = ball(graph, a, girth - 1)
            if b not in nearby:
                mapping[b] = a
                direct += 1
            else:
                # Allow a short candidate even when another b' would be safe.
                excluded = ball(graph, a, girth) | ball(graph, b, girth)
                donor = next((d for d in vertices[side] if d in mapping and
                              mapping[d] not in excluded), None)
                if donor is None:
                    b = next((v for v in new if v not in nearby), None)
                    assert b is not None, "fixture has no safe direct match or remote donor"
                    mapping[b] = a
                    direct += 1
                else:
                    c = mapping.pop(donor)
                    # Split c from donor, routing edges by their true owner.
                    split = adjacency(current())
                    assert donor not in ball(split, c, girth - 1)
                    assert donor not in ball(split, a, girth - 1)
                    mapping[donor] = a
                    after_first = adjacency(current())
                    assert b not in ball(after_first, c, girth - 1)
                    mapping[b] = c
                    swaps += 1
                    check_girth(current(), girth)
            new.remove(b)
            old.pop(0)
    check_girth(current(), girth)
    assert master == saved
    for side in (0, 1):
        assert {mapping[v] for v in vertices[side]} == set(
            range(clouds[side] * size, (clouds[side] + 1) * size))
    inverse = {value: key for key, value in mapping.items()}
    assert Counter((inverse[x], inverse[y]) for x, y in image()) == Counter(local_edges)
    degrees = Counter(v for edge in image() for v in edge)
    assert set(degrees) == set(mapping.values())
    assert set(degrees.values()) == {len(offsets)}
    batch = 1 + max((label for label, _ in saved), default=0)
    master.extend((batch, edge) for edge in image())
    assert master[:len(saved)] == saved
    return direct, swaps, len(local_edges)


def main():
    rng = Random(137)
    size = 13
    # The old edge closes a length-two walk if the two index-zero ports are
    # identified. Its previously glued index-one donor is disconnected.
    master = [(0, (0, size))]
    required = glue(master, (0, 1), size, [0], 5, rng, forced=True)
    assert required[1] == 1
    assert (1, (0, size + 1)) in master and (1, (1, size)) in master

    totals = list(required)
    batches = 1
    for size, girth, schedule in (
            (41, 4, [((0, 1), (0, 1)), ((0, 1), (0,)), ((1, 2), (0, 1, 3)),
                     ((2, 0), (0,))]),
            (157, 6, [((0, 1), (0, 1)), ((1, 2), (0, 1)),
                     ((0, 1), (0,)), ((2, 0), (0,))])):
        rng = Random(137)
        master = []
        expected_degrees = Counter()
        for pair, offsets in schedule:
            result = glue(master, pair, size, offsets, girth, rng)
            totals = [x + y for x, y in zip(totals, result)]
            batches += 1
            for s in pair:
                for u in range(s * size, (s + 1) * size):
                    expected_degrees[u] += len(offsets)
            assert Counter(v for _, edge in master for v in edge) == expected_degrees
        check_girth([edge for _, edge in master], girth)
    print(f'{batches} batches, {totals[0]} direct identifications, {totals[1]} swaps, '
          f'{totals[2]} labelled template edges. Forced repair {required[1]}.')


if __name__ == '__main__':
    main()
