"""Sharp word-aware requests, including actual projected words and mask rivals."""

from collections import Counter
from itertools import combinations, product

from check_edge_matches_for_independently_scaled_old_quotients import print_old, flip
from matching_scaled_edge_quotients_after_the_words_arrive import after, budget, plan
from reading_a_coloring_from_scaled_demand_quotients import Arm, read_arm, ordered, requested


def grids():
    return {
        12: [(i, j) for i in range(3) for j in range(5) if i != j],
        13: list(product(range(3), range(5)))[:13],
        14: list(product(range(3), range(5)))[:14],
        15: list(product(range(3), range(5))),
    }


def transposition_check():
    count = 0
    for n, cells in grids().items():
        for subset in combinations(cells, 5 if n == 12 else 6):
            # A missed pair has two different colors in both arms and at
            # least one new cross entry is already used on the clique.
            assert any(i != k and j != l and ((i, l) in cells or (k, j) in cells)
                       for (i, j), (k, l) in combinations(subset, 2))
            count += 1
        if n in (13, 15):
            assert all((i, i) in cells for i in range(3))
            # For a simultaneous full batch of disjoint edges, record
            # how many same-row edges were read before a first cross-row
            # request. The reserved diagonal endpoints remain available.
            sizes = tuple(Counter(i for i, _ in cells)[j] for j in range(3))
            for p in product(*(range(1+c//2) for c in sizes)):
                left = tuple(c-2*x for c, x in zip(sizes, p))
                assert min(left) >= 1
                if any(h == 5 for h in left):
                    assert sum(p) < budget(n)-1
            for subset in combinations(cells, 5):
                if len(set(i for i, _ in subset)) > 1:
                    assert any(i != k and j != l and ((i, l) in cells or (k, j) in cells)
                               for (i, j), (k, l) in combinations(subset, 2))
    print("checked unmarked clique sets", count)


def split(n, u):
    cells = grids()[u]
    missing = [x for x in grids()[15] if x not in cells]
    return cells+[missing[i % len(missing)] for i in range(n-u)]


def quoted(colors, u, extra=(), rival=()):
    n = len(colors)
    edges = [e for e in combinations(range(n), 2) if e[0] < u or e in extra]
    arms = {}
    names = {}
    for r, q in enumerate((3, 5)):
        rows, y, names[q], _ = print_old(q, edges, [x[r] for x in colors], 582+q, True)
        arms[q] = read_arm(q, rows, y)
    left, right = arms[3], arms[5]
    by_left = {v: k for k, v in names[3].items()}
    shots = []
    for p in [list(range(n)), *rival]:
        observed = []

        def price(slot):
            i, j = by_left[slot]
            observed.append(slot)
            return names[5][ordered(p[i], p[j])]

        outcome = after(left, right, price)
        direct = [(colors[i][0], colors[p[i]][1]) for i in range(n)]
        assert bool(outcome) == all(direct[i] != direct[j] for i, j in edges)
        if outcome:
            ans = dict(zip(outcome.vertices, outcome.colors))
            assert len(ans) == n-12 and len(set(ans.values())) <= 3
            assert all(ans[x] != ans[y] for x, y in outcome.edges)
            assert outcome.queries == len(observed) <= budget(n)
            # Verify every transported color against the held ground truth,
            # allowing the independent affine renaming of each arm.
            for side in (0, 1):
                pairs = []
                for v in range(len(outcome.joint)):
                    subset = [name for name, ends in right.edges.items() if v in ends]
                    original, = set.intersection(*(set(edge) for edge, name in names[5].items()
                                                   if name in subset))
                    pairs.append((direct[p.index(original)][side], outcome.joint[v][side]))
                q = (3, 5)[side]
                assert any(all((a*x+b) % q == y for x, y in pairs)
                           for a in range(1, q) for b in range(q))
        assert len(observed) == len(set(observed))
        shots.append((tuple(observed), bool(outcome)))
    assert all(s == shots[0][0] for s, _ in shots)
    print("case", n, u, "prior", len(requested(left)), "given", len(shots[0][0]),
          "bound", budget(n), "answers", [v for _, v in shots])
    return len(shots[0][0])


def capacity():
    checked = 0
    for n in range(12, 51):
        hit = 0
        for u in range(12, min(15, n)+1):
            w = n-u
            if w == 1:
                continue
            E = [e for e in combinations(range(n), 2) if e[0] < u]
            for a, b in product(range(6), repeat=2):
                c = u-a-b
                if not 0 <= c <= b <= a:
                    continue
                for i in range(w+1):
                    for j in range(i+1):
                        k = w-i-j
                        if not 0 <= k <= j or sum(bool(z) for z in (i, j, k)) > 15-u:
                            continue
                        counts = (a, b, c, i, j, k)
                        val = tuple(r % 3 for r, v in enumerate(counts) for _ in range(v))
                        arm = Arm(dict(enumerate(E)), tuple(range(u)), tuple(range(u, n)), val, 1)
                        tokens = plan(arm)[2]
                        assert len(tokens) == len({e for _, e, _, _ in tokens}) <= budget(n)
                        hit = max(hit, len(tokens))
                        checked += 1
        assert hit == budget(n)
    print("tested class sizes", checked)


if __name__ == "__main__":
    transposition_check()
    capacity()
    for n, colors in grids().items():
        assert quoted(colors, n) == budget(n)
    for n in (16, 19, 24, 28):
        assert quoted(split(n, 12), 12, rival=[flip(n, 12, 13)]) == budget(n)
    for u in (13, 14):
        quoted(split(17, u), u, rival=[flip(17, u, u+1)])
    quoted(grids()[12]+[(x, x) for x in (0, 1, 2, 0, 1)], 12,
           extra={(12, 13), (13, 14), (14, 15), (15, 16)})
