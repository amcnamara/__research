"""Each of three separate queries needs a word, with switching and pairing shared."""

from itertools import combinations

from checking_a_pairing_on_every_ternary_wheel_request import (
    Random,
    enumerate_words,
    frames_raw,
    printed_rows,
    read,
    score,
    three,
    transformed,
    wire,
)


def run():
    A = [4, 11, 0, 17, 2, 9, 18, 1, 6, 3, 8, 7, 10, 19, 12, 5, 14, 13, 16, 15]
    N = {5, 10, 12, 16}
    G, cut, m, Q = frames_raw(A, N)
    W = enumerate_words(A, N)
    L = []
    for F in Q:
        a, *rest = sorted(F)
        f = next(
            k
            for k in range(512)
            if {j for j, (u, v) in enumerate(G) if (k >> u ^ k >> v) & 1} == F ^ N
        )
        for b in rest:
            R = [
                x
                for x in W
                if (x[a] + (-1) ** ((f >> (a // 2) ^ f >> (b // 2)) & 1) * x[b]) % 3
                == 0
            ]
            L.append({j for j in A if any(x[j] for x in R)})
    print(
        "cut",
        cut,
        "words",
        len(W),
        "frames",
        len(Q),
        "distinct",
        len(set(map(frozenset, L))),
        "failures",
        sorted({tuple(sorted(set(A) - r)) for r in L}),
    )
    for d in range(1, 9):
        X = next(
            (x for x in combinations(range(20), d) if all(not set(x) <= r for r in L)),
            None,
        )
        if X:
            break
    assert X == (10, 14, 18) and len(W) == 103 and len(Q) == 10 and m == 4
    assert all(any(set(y) <= r for r in L) for y in combinations(range(20), 2))
    assert [len([w for w in W if w[e] == 1]) for e in X] == [27, 23, 27]
    print(X, [len([w for w in W if w[e] == 1]) for e in X])
    for seed in (37, 38):
        C, K = transformed(printed_rows(len(A) * 3, three(A, N)), Random(seed))
        for e in X:
            key = wire(K, e)
            log = []
            w = read(C, key, log, contract=False)
            assert w and score(C, w) == 0 and ("forced", False) in log
            print(e, key, score(C, w) if w else w, log[-1])


if __name__ == "__main__":
    run()
