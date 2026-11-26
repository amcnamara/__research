"""Compare the graph characterizations with complete small Boolean cubes."""
from itertools import combinations, product


def components(rows, allowed):
    rest = allowed
    while rest:
        front = rest & -rest
        visited = front
        while front:
            vertex = front & -front
            front ^= vertex
            neighbors = rows[vertex.bit_length() - 1] & rest & ~visited
            front |= neighbors
            visited |= neighbors
        rest ^= visited
        yield visited


def feasible(rows, marks, subset):
    return all(
        not (subset >> i & 1) or ((neighbors & subset).bit_count() & 1) == (marks >> i & 1)
        for i, neighbors in enumerate(rows)
    )


def predicted(rows, labels, target):
    if target == 0 or target in labels:
        return True
    x, y = (value for value in (1, 2, 3) if value != target)
    left = sum(1 << i for i, v in enumerate(labels) if v == x)
    right = sum(1 << i for i, v in enumerate(labels) if v == y)
    if any(right & ~row for i, row in enumerate(rows) if left >> i & 1):
        return True
    trimmed = [
        row & ~(right if label == x else left if label == y else 0)
        for row, label in zip(rows, labels)
    ]
    return any(c & left and c & right for c in components(trimmed, (1 << len(rows)) - 1))


def main():
    n = 4
    cube = range(1 << n)
    edges = list(combinations(range(n), 2))
    spans = readouts = 0
    for mask in range(1 << len(edges)):
        rows = [0] * n
        for j, (u, v) in enumerate(edges):
            if mask >> j & 1:
                rows[u] |= 1 << v
                rows[v] |= 1 << u
        groups = list(components(rows, (1 << n) - 1))
        for marks in cube:
            actual = {0}
            for s in cube:
                if feasible(rows, marks, s):
                    actual |= {t ^ s for t in actual}
            predicted_span = {s for s in cube if all((s & c & marks).bit_count() % 2 == 0 for c in groups)}
            assert actual == predicted_span
            spans += 1
        even = [s for s in cube if feasible(rows, 0, s)]
        for labels in product(range(4), repeat=n):
            values = [0]
            for label in labels:
                values += [x ^ label for x in values]
            image = {values[s] for s in even}
            for target in range(4):
                assert predicted(rows, labels, target) == (target in image)
                readouts += 1
    print(f"{spans} marked graph spans and {readouts} joint readouts agree on four vertices")


if __name__ == "__main__":
    main()
