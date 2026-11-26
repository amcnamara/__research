"""Check exposed-point diameters and the path/cycle-cover realization."""

from itertools import product
from random import Random


def syndrome(x, blocks, n):
    mask = (1 << n) - 1
    return sum((((x >> (j * n)) & mask).bit_count() % 2) << j for j in range(blocks))


def key_cost(x, c):
    return sum(a for i, a in enumerate(c) if x >> i & 1)


def verify_query(x0, hidden, blocks, n, masks, targets, c):
    def admissible(x):
        return all(((x & eq).bit_count() & 1) == b for eq, b in zip(masks, targets))
    best = min((key_cost(x, c) for x in x0 if admissible(x)), default=float('inf'))
    improved = [x for x in hidden if admissible(x) and key_cost(x, c) < best]
    block_mask = (1 << n) - 1
    for j, u in enumerate(improved):
        for v in improved[:j]:
            dist = sum(bool(((u ^ v) >> (i * n)) & block_mask) for i in range(blocks))
            assert dist <= len(masks)
    return len(improved)


def check_automaton(n, goal, u):
    # Build only reachable nodes; cycles of a matching permutation are checked
    # by elementary perfect-matching enumeration independently of the DAG traversal.
    k = 2
    layers = [{(0, True): 0}]
    arcs = [[]]
    for i in range(k * n):
        nxt = {}
        for (state, same), source in layers[-1].items():
            for bit in (0, 1):
                key = (state ^ (bit << (i // n)), same and u is not None and bit == ((u >> i) & 1))
                if key not in nxt:
                    nxt[key] = len(arcs)
                    arcs.append([])
                arcs[source].append((nxt[key], bit << i))
        layers.append(nxt)
    t = len(arcs)
    arcs.append([(0, 0)])
    for (state, same), v in layers[-1].items():
        if state != goal or same:
            arcs[v].append((t, 0))
    for j in range(1, len(arcs)):
        arcs[j].append((j, 0))

    results = []
    # Branch on the most constrained remaining row; unused loops then force themselves.
    def visit(rows, taken, word):
        if not rows:
            results.append(word)
            return
        options = {r: [(v, w) for v, w in arcs[r] if not (taken >> v) & 1] for r in rows}
        r = min(rows, key=lambda row: len(options[row]))
        for v, w in options[r]:
            visit(rows - {r}, taken | (1 << v), word | w)
    visit(set(range(len(arcs))), 0, 0)
    expected = [x for x in range(1 << (k * n)) if syndrome(x, k, n) != goal or x == u]
    assert sorted(results) == expected
    return len(results)


def main():
    rng = Random(870342)
    queries = exposed = 0
    for k, n in ((2, 2), (2, 4), (3, 2), (3, 3)):
        x0 = [x for x in range(1 << (k * n)) if syndrome(x, k, n) != 0]
        hidden = sorted(set(range(1 << (k*n))) - set(x0))
        for q in range(k):
            for _ in range(230):
                masks = [rng.randrange(1, 1 << (k*n)) for _ in range(q)]
                desired = [rng.randrange(2) for _ in masks]
                c = [rng.randrange(-5, 6) for _ in range(k*n)]
                exposed += verify_query(x0, hidden, k, n, masks, desired, c)
                queries += 1
    total = 0
    for n in (1, 2):
        for goal in range(4):
            options = [None] + [x for x in range(1 << (2*n)) if syndrome(x, 2, n) == goal]
            for u in options:
                total += check_automaton(n, goal, u)
    print(queries, "adaptive-query building blocks,", exposed, "strict improvements,", total, "matching words")


if __name__ == '__main__':
    main()
