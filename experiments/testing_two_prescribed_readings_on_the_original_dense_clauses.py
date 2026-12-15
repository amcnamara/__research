"""Joint literals on actual shuffled prints, with two earlier search controls."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

from looking_for_a_visible_kernel_in_one_ternary_basis import response
from retaining_one_ternary_reading_while_choosing_another import (
    blocks,
    choices,
    f,
    frames,
    homogeneous,
    legal,
    measure,
    partitions,
    positive,
    prescribe,
    read,
    read_many,
    signed,
)
from testing_dense_shifts_and_the_two_changed_lines import (
    Field,
    Selector,
    affine,
    calls,
    controls,
    crossed,
    examples,
    force,
    graph,
    packet,
    ports,
    printed_rows,
    probe,
    score,
    transformed,
)


def width(P, e):
    W = set()
    todo = set(range(len(P)))
    size = 0
    while todo:
        i = min(
            todo, key=lambda i: (len(W.symmetric_difference(P[i])), e not in P[i], i)
        )
        W.symmetric_difference_update(P[i])
        todo.remove(i)
        size = max(size, len(W))
    return size


def measured(P, d, e, g, h, b):
    # Track the two partial sums and the crossing labels.
    todo = set(range(len(P)))
    boundary = set()
    keep = {((), 0, 0)}
    while todo:
        i = min(
            todo,
            key=lambda i: (len(boundary.symmetric_difference(P[i])), e not in P[i], i),
        )
        todo.remove(i)
        Z = P[i]
        old = sorted(boundary)
        boundary.symmetric_difference_update(Z)
        after = sorted(boundary)
        nextkeys = set()
        old_ids = [old.index(t) for t in Z if t in old]
        buckets = defaultdict(list)
        for v, p, q in keep:
            buckets[tuple(v[j] for j in old_ids)].append((v, p, q))
        for y in product(range(3), repeat=4):
            A = dict(zip(Z, y))
            if A.get(g, 0) or not legal([Z], d, A):
                continue
            I = [(old.index(t), v) for t, v in A.items() if t in old]
            J = [(old.index(t), 0) if t in old else (-1, A[t]) for t in after]
            x, z = [sum(A[t] for t in (j, g, h) if t in Z[2:]) for j in (e, b)]
            for values, p, q in buckets[tuple(r for j, r in I)]:
                nextkeys.add(
                    (
                        tuple(r if j < 0 else values[j] for j, r in J),
                        (p + x) % 3,
                        (q + z) % 3,
                    )
                )
        keep = nextkeys
    return len(keep)


def compare(C, L, R):
    M = f.RainbowSource(C)
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    sides, E = f.identify(M.triples, parallel=True)
    cells = next(iter(partitions(sides, E)))
    _, D = frames(E, cells)
    charts = list(positive(E, D, rare[L]))
    rows, P, form, d, e, g, h, _S, v = charts[0]
    b = next(j for j in form if rare[R] in E[j][2].values())
    widths = [width(A[1], A[4]) for A in charts]
    if widths[0] <= 10:
        assert measured(P, d, e, g, h, b) == 9
    C0, lines = f.equations(rows)
    I, _ = f.choose(C0, lines)
    A, p, c, x = response(C0, lines, I, f.L(e + 1))
    _, q, _, y = response(C0, lines, I, f.L(b + 1))
    seen = set()
    sizes = []
    for r in range(4):
        for ids in combinations(range(len(I)), r):
            H = sum(1 << i for i in ids)

            def restrict(t, s=0, H=H):
                a, b = t
                return f.plus(((a & H) << 1, (b & H) << 1), f.L(0, s))

            B = [restrict(A[i], c[i]) for i in ids]
            if not f.solution(B):
                continue
            for a, v in product(range(3), repeat=2):
                if (a, v) not in seen and f.solution(
                    B + [restrict(p, x - a), restrict(q, y - v)]
                ):
                    seen.add((a, v))
            if len(seen) == 9:
                break
        sizes.append(len(seen))
        if len(seen) == 9:
            break
    return tuple(widths), sizes


def joint_check(C, J, W):
    assert not score(C, W)
    D = C
    for key in J:
        D = force(D, key)
    X = W | {len(W) + 1 + j: 0 for j in range(2 * len(J))}
    assert not score(D, X)
    return D, X


def small():
    for k, n in ((2, 13), (3, 11), (4, 12)):
        rows = [()]
        for _ in range(n):
            rows = [
                x + (t,)
                for x, t in product(rows, range(3))
                if next(choices(k, x + (t,)), None) is None
            ]
        assert not rows
    for k in range(2, 55):
        for w, p in blocks(k):
            z, c = homogeneous(k, p)
            if k % 3 == 1:
                assert c
            a = [0] * k + list(map(int, w)) + [0] * k
            assert all(
                a[i] == sum(a[i - k : i] if t == "F" else a[i + 1 : i + k + 1]) % 3
                for i, t in enumerate(p, k)
            )
            if k % 6 == 1 and len(p) == k + 4:
                assert not sum((-1) ** i * int(t) for i, t in enumerate(w)) % 3
                assert z == list(
                    map(
                        int,
                        "0" * (k - 1)
                        + "1"
                        + "0" * (k - 1)
                        + "21021"
                        + "21" * ((k - 5) // 2)
                        + "22001",
                    )
                )
    print("block fluxes through 54", flush=True)


def lists():
    r = Random(23)
    stats = Counter()
    for k in range(2, 23):
        for h in range(2, 9):
            n = h * (12 * k + 8)
            U = [(2 * i + 1, 2 * i) for i in range(n)]
            J = list(range(0, n, n // h))
            Q = [(Counter(U[j]), r.randrange(3)) for j in J]
            P = ports(graph(n, k + 1))
            for a in range(6):
                d = {j: r.randrange(3) for j in range(2 * n)}
                if a == 3:
                    d = {j: 1 + (j // 2) % 2 for j in range(2 * n)}
                d[0] = (d[0] - sum(d.values())) % 3
                X = prescribe(U, k, d, J, Q, L := [])
                assert X and legal(P, d, X) and all(measure(W, X) == t for W, t in Q)
                stats[k % 3, len(L[0][-1])] += 1
    print("lists", sum(stats.values()), sorted(stats.items()), flush=True)


def fixture(n, k, d, g, h, s):
    c = d | {g: d[h], h: d[g]}
    T = affine(crossed(graph(n, k + 1), g, h), (g, h), c)
    return transformed(printed_rows(len(T) // 3, T), Random(s))


def growing():
    for k, h in ((2, 8), (3, 5), (5, 6), (9, 4), (4, 8), (7, 5), (13, 3)):
        n = h * (12 * k + 9 + (k % 3 == 1))
        r = Random(k)
        d = {j: r.randrange(3) for j in range(2 * n)}
        if k % 3 == 1:
            d = {j: 1 + (j // 2 % 2) for j in range(2 * n)}
        d[0] = (d[0] - sum(d.values())) % 3
        for s in (37, 38):
            C, K = fixture(n, k, d, 0, 1, s)
            J = [
                K[9 * (2 * i + 3) + 1 + 3 * (j % 3 if k % 3 == 1 else r.randrange(3))]
                for j, i in enumerate(range(0, n, n // h))
            ]
            Y = read_many(C, J, L := [])
            print("many", len(C), k, n, h, s, J, L[-1][-1], flush=True)
            joint_check(C, J, Y)
            if k % 6 == 1:
                assert all(len(p) == k + 4 for i, w, p in L[0][2])
    for k in (2, 4, 7):
        n = 2 * (26 * k + 24)
        rng = Random(k)
        d = {j: rng.randrange(3) for j in range(2 * n)}
        d[0] = (d[0] - sum(d.values())) % 3
        for s in (37, 38):
            C, K = fixture(n, k, d, 0, n, s)
            for e, b in ((0, n), (0, n + 1), (3, n + 3)):
                R = signed(C, K[9 * e + 1], K[9 * b + 1], L := [])
                print(
                    "far",
                    len(C),
                    k,
                    n,
                    s,
                    e,
                    b,
                    len(R),
                    sorted(R)[:3],
                    L[0][0],
                    flush=True,
                )
                assert R and len(R) == (3 if (e, b) == (0, n) else 9)
                for J, Y in R.items():
                    joint_check(C, J, Y)
                if len(R) == 3:
                    j = K[1]
                    l = next(
                        K[9 * b + 1 + 3 * t]
                        for t in range(3)
                        if (j, K[9 * b + 1 + 3 * t]) not in R
                    )
                    assert read(C, j, l) is False


def original():
    last = []
    for name, k, n, d in examples():
        for s in (37, 38):
            C, K = fixture(n, k, d, 0, 1, s)
            J = [[K[9 * e + 1 + 3 * b] for b in range(3)] for e in (3, n // 2 * 2 + 1)]
            R = signed(C, J[0][0], J[1][0], L := [])
            assert set(R) == set(product(*J))
            for (i, j), W in R.items():
                D, X = joint_check(C, [i, j], W)
                assert score(force(force(C, i), J[1][(J[1].index(j) + 1) % 3]), X) == 1
                if name == "alternate" and k == 2 and (i, j) == (J[0][0], J[1][0]):
                    S = Selector(X, D, s - 37)
                    m = 2 * len(X)
                    assert S.variables[m : m + 2] == bytes((38 - s, s - 37))
                    probe(Field(S.Q), S)
                    last.append(S.variables[m + 1])
            print(name, k, n, s, J, L, compare(C, J[0][0], J[1][0]), flush=True)
    return last


if __name__ == "__main__":
    small()
    growing()
    last = original()
    lists()
    controls()
    calls(packet(), last)
