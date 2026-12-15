"""Check a finite miss, the offset change and the growing theorem on actual signed rows."""

from collections import Counter
from itertools import combinations, product
from random import Random

from extending_two_nearby_colours_on_a_ternary_circulant import near, read
from testing_two_prescribed_readings_on_the_original_dense_clauses import (
    Field,
    Selector,
    calls,
    controls,
    examples,
    f,
    fixture,
    frames,
    graph,
    joint_check,
    legal,
    measured,
    packet,
    partitions,
    ports,
    positive,
    probe,
    response,
    signed,
    width,
)


def trial(C, J, cap=2):
    M = f.RainbowSource(C)
    rare = {
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1): i
        for i, (s, (b, m)) in enumerate(zip(M.source.cores, M.local))
    }
    sides, E = f.identify(M.triples, parallel=True)
    cells = next(iter(partitions(sides, E)))
    _, D = frames(E, cells)
    rows, P, form, d, e, g, h, _, _ = next(positive(E, D, rare[J[0][0]]))
    b = next(j for j in form if rare[J[1][0]] in E[j][2].values())
    C0, lines = f.equations(rows)
    I, _ = f.choose(C0, lines)
    A, p, c, x = response(C0, lines, I, f.L(e + 1))
    _, q, _, y = response(C0, lines, I, f.L(b + 1))
    seen = {}
    sizes = []
    coverage = []
    hit = {}

    def labels(j):
        idx = {v: k for k, v in rare.items()}
        return {x: idx[q] for (x, y), q in E[j][2].items()}

    L = labels(e)
    R = labels(b)
    for r in range(cap + 1):
        for ids in combinations(range(len(I)), r):
            H = sum(1 << i for i in ids)

            def restrict(t, s=0, H=H):
                a, b = t
                return f.plus(((a & H) << 1, (b & H) << 1), f.L(0, s))

            B = [restrict(A[i], c[i]) for i in ids]
            if not f.solution(B):
                continue
            for a, v in product(range(3), repeat=2):
                if (a, v) in seen:
                    continue
                if f.solution(B + [restrict(p, x - a), restrict(q, y - v)]):
                    sol = f.solution(
                        C0
                        + [lines[t ^ (j in ids)] for j, t in enumerate(I)]
                        + [f.plus(f.L(w + 1), f.L(0, -u)) for w, u in [(e, a), (b, v)]]
                    )
                    W = M.old_word(f.lift(E, D, rows, sol), pay=False)
                    joint_check(C, (L[a], R[v]), W)
                    seen[a, v] = ids
                    hit[L[a], R[v]] = W
            if len(seen) == 9:
                break
        sizes.append(len(seen))
        coverage.append(
            [len({(a + i * b) % 3 for a, b in seen}) for i in range(3)]
            + [len({b for a, b in seen})]
        )
        if len(seen) == 9:
            break
    assert not signed(C, J[0][0], J[1][0])
    w = width(P, e)
    if cap == 3 and w <= 10:
        assert measured(P, d, e, g, h, b) == 9
    return sizes, coverage, w, hit


def dense():
    last = []
    for name, k, n, d in examples():
        for s in (37, 38):
            C, K = fixture(n, k, d, 0, 1, s)
            J = [[K[9 * e + 1 + 3 * b] for b in range(3)] for e in (3, 5)]
            sizes, coverage, w, hit = trial(C, J, 3)
            print(name, k, n, s, J, sizes, coverage, w, flush=True)
            assert set(hit) == set(product(*J))
            if name == "alternate" and k == 2:
                assert sizes == [1, 6, 7, 9] and coverage[2] == [3] * 4
                pair = J[0][0], J[1][0]
                D, X = joint_check(C, pair, hit[pair])
                S = Selector(X, D, s - 37)
                m = 2 * len(X)
                assert S.variables[m : m + 2] == bytes((38 - s, s - 37))
                probe(Field(S.Q), S)
                last.append(S.variables[m + 1])
            else:
                assert sizes == [1, 9]
    return last


def direct():
    rng = Random(55)
    for k in range(2, 17):
        n = 52 * k + 40
        U = [(2 * i + 1, 2 * i) for i in range(n)]
        E = ports(graph(n, k + 1))
        T = Counter()
        for i in range(22):
            j = rng.randint(1, 2 * k + 1) if i < 15 else rng.randint(2 * k + 2, n // 2)
            cand = [0, j] + rng.sample(range(min(4 * k, n)), 2)

            def ok(A, n=n, k=k):
                return (
                    len({v % n for a in A for v in (a // 2, a // 2 + k + 1 - (a % 2))})
                    == 8
                )

            for _ in range(1000):
                A = [2 * u + rng.randrange(2) for u in cand]
                if ok(A):
                    break
                cand = [0, j] + rng.sample(range(5 * k), 2)
            e, b, g, h = A
            assert ok(A)
            d = {q: rng.randrange(3) for q in range(2 * n)}
            d[0] = (d[0] - sum(d.values())) % 3
            S = near(U, k, d, Counter((e, g, h)), Counter((b, g, h)), L := [])
            assert S and all(legal(E, d, R) for R in S.values()), (k, j, A, L)
            T[len(L[-1][-1])] += 1
        print(k, T, flush=True)


def words(n, k, R):
    def rec(a):
        j = len(a) - k
        if len(a) == n:
            if not all(
                (a[i] + c + R[i] - sum(a[(i - t) % n] for t in range(1, k + 1))) % 3
                == 0
                or (a[i] + c - sum(a[(i + t) % n] for t in range(1, k + 1))) % 3 == 0
                for i in (*range(k), *range(n - k, n))
            ):
                return
            Y = []
            for i, z in enumerate(a):
                b = (c - sum(a[(i + t) % n] for t in range(1, k + 1))) % 3
                Y.extend([b, (z - b) % 3])
            yield Y
            return
        B = (a[j] + c + R[j] - sum(a[j - k : j])) % 3
        for w in range(3) if not B else [(a[j] + c - sum(a[j + 1 :])) % 3]:
            yield from rec(a + [w])

    for c in range(3):
        for z in product(range(3), repeat=2 * k - 1):
            yield from rec([0] + list(z))


def ends(n, k, j):
    return {j // 2, (j // 2 + k + 1 - j % 2) % n}


def sample(n, k, R, L, s):
    g, h, e, t = L
    assert len(set.union(*(ends(n, k, j) for j in L))) == 8
    d = {
        2 * j + w: (1 - 2 * w) * R[(j + k + 1 - w) % n] % 3
        for j in range(n)
        for w in range(2)
    }
    C, K = fixture(n, k, d, g, h, s)
    J = [[K[9 * j + 1 + 3 * ((x + 2 * (j % 2)) % 3)] for x in range(3)] for j in (e, t)]
    T = signed(C, J[0][1], J[1][1], A := [], backend=near)
    assert T, (n, k, L, s, A)
    print(len(C), k, s, J, A, len(T), flush=True)
    for pair, W in T.items():
        joint_check(C, pair, W)
    return C, J, T, d


def finite():
    for s in (37, 38):
        prior = None
        for r in (1, 2):
            R = r, 1, 1, 2, 0, 2, 2, 1
            C, J, T, d = sample(8, 2, R, (3, 11, 1, 9), s)
            if prior:
                assert prior == J
            prior = J
            X = list(words(8, 2, R))
            assert all(legal(ports(graph(8, 3)), d, dict(enumerate(w))) for w in X)
            A = Counter(
                ((w[1] + w[3] + w[11]) % 3, (w[9] + w[3] + w[11]) % 3) for w in X
            )
            assert {(J[0][i], J[1][j]) for i, j in A} == set(T)
            counts = [A[p] for p in product(range(3), repeat=2)]
            print("counts", s, counts)
            if r == 1:
                assert counts == [9, 6, 8, 5, 0, 10, 4, 7, 7]
                assert read(C, J[0][1], J[1][1]) is False
                sizes, coverage, w, hit = trial(C, J, 8)
                assert coverage[-1] == [3] * 4 and hit.keys() == T.keys()
                print("fixed basis", s, w, sizes, coverage)
            else:
                assert len(T) == 9
                joint_check(C, [J[0][1], J[1][1]], read(C, J[0][1], J[1][1]))


def growing():
    for k in (2, 3, 4, 5, 6, 7, 10):
        n = 52 * k + 40
        r = Random(k)
        R = (
            [r.randrange(3) for i in range(n)]
            if k != 2
            else [1, 1, 1, 2, 0, 2, 2, 1] * (n // 8)
        )
        for far in (False, True):
            j = 2 * (n // 2) + 1 if far else 9 if k == 2 else 3
            L = next(
                (a, b, 1, j)
                for a, b in combinations(range(2, 25), 2)
                if len(set.union(*(ends(n, k, i) for i in (a, b, 1, j)))) == 8
            )
            if k == 2 and not far:
                L = (3, 11, 1, 9)
            for s in (37, 38):
                assert len(sample(n, k, R, L, s)[2]) == 9


if __name__ == "__main__":
    finite()
    last = dense()
    growing()
    direct()
    controls()
    calls(packet(), last)
