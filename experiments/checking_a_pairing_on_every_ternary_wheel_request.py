"""Independent pairing controls on small charts and both clause polarities."""

from itertools import product

from checking_the_ternary_span_and_two_link_transport import ports
from checking_two_adjacent_pairs_at_a_missing_centre import (
    Field,
    Random,
    Selector,
    calls,
    controls,
    force,
    packet,
    printed_rows,
    probe,
    score,
    transformed,
)
from pairing_the_four_reversed_tails_on_actual_ternary_words import read
from reading_three_unavoidable_reversals_on_a_ternary_chart import options, three

CORE = [10, 17, 16, 9, 5, 15, 14, 4, 11, 0, 12, 8, 1, 13, 2, 6, 3, 7]
MARK = {5, 6, 10, 13}


def frames_raw(A, N):
    G = [(x // 2, i // 2) for x, i in enumerate([A.index(e) for e in range(len(A))])]
    cuts = []
    for mask in range(1 << (len(A) // 2 - 1)):
        boundary = {e for e, (a, b) in enumerate(G) if (mask >> a ^ mask >> b) & 1}
        cuts.append((len(boundary), mask, N ^ boundary))
    return (
        G,
        min(cuts[1:]),
        min(len(s) for _, _, s in cuts),
        [s for _, _, s in cuts if len(s) == 4],
    )


def enumerate_words(A, N):
    P = ports(A)
    O = [options(R, N) for R in P]

    def rec(t, X):
        if not t:
            yield X
            return
        j = min(t, key=lambda i: len(set(P[i]) - X.keys()))
        for y in O[j]:
            if all(X.get(e, v) == v for e, v in y.items()):
                yield from rec(t - {j}, X | y)

    return list(rec(set(range(len(P))), {}))


from one_fixed_pairing_across_every_conserved_ternary_wheel import grow, solve
from one_fixed_pairing_across_every_conserved_ternary_wheel import read as wheels


def grid(d):
    A = [
        2 * (i * d + (j - 1) % d) + t if t == 0 else 2 * (((i - 1) % d) * d + j) + 1
        for i in range(d)
        for j in range(d)
        for t in range(2)
    ]
    return grow(A, {2 * d * i for i in range(4)})


SMALL = [8, 7, 0, 9, 2, 1, 4, 3, 6, 5]
SIGNED = {0, 1, 2, 6}


def wire(K, e, v=1):
    return K[9 * e + 3 * ((v + 2 * (e % 2)) % 3) + 1]


def compact():
    _, cut, minimum, Q = frames_raw(CORE, MARK)
    W = enumerate_words(CORE, MARK)
    X = [x for x in W if x[14] == 1]
    assert (cut[0], minimum, len(Q), len(W), len(X)) == (2, 4, 1, 133, 8)
    assert all(sum(x[j] != 0 for j in MARK) == 3 for x in X)
    G, cut, minimum, Q = frames_raw(SMALL, SIGNED)
    assert cut[0] == minimum == 4 and len(Q) == 10
    W = enumerate_words(SMALL, SIGNED)
    cover = []
    for F in Q:
        a, *rest = sorted(F)
        f = next(
            k
            for k in range(16)
            if {j for j, (u, v) in enumerate(G) if (k >> u ^ k >> v) & 1} == F ^ SIGNED
        )
        for b in rest:
            A = [
                x
                for x in W
                if (x[a] + (-1) ** ((f >> (a // 2) ^ f >> (b // 2)) & 1) * x[b]) % 3
                == 0
            ]
            cover.append({j for j in SMALL if any(x[j] for x in A)})
    assert {len(s) for s in cover} == {6}
    assert set.union(*cover) == set(SMALL)
    print("five cells", len(W), len(cover), len(set(map(frozenset, cover))), "patterns")
    for seed in (37, 38):
        for A, N, indices in ((CORE, MARK, [14]), (SMALL, SIGNED, range(10))):
            C, K = transformed(printed_rows(len(A) * 3, three(A, N)), Random(seed))
            keys = [wire(K, e) for e in indices]
            for key in keys:
                log = []
                w = read(C, key, log, contract=False)
                assert w and score(C, w) == 0 and ("forced", A == CORE) in log
            print(seed, len(C), keys)


def actual():
    A, N = grid(4)
    for e, v in product(range(len(A)), range(3)):
        log = []
        X = solve(ports(A), N, e, v, log)
        assert X and X[e] == v
    print("all", len(A) * 3, "chart requests")
    markers = []
    for seed in (37, 38):
        for d in (4, 5, 7, 10):
            A, N = grid(d)
            C, K = transformed(printed_rows(len(A) * 3, three(A, N)), Random(seed))
            older = []
            assert read(C, wire(K, 4), older) is None and older[-1][0] == "sizes"
            seen = set()
            keys = []
            for e in (4, 2, 0):
                key = wire(K, e)
                keys.append(key)
                log = []
                W = wheels(C, key, log)
                assert W and W[abs(key)] == int(key > 0) and score(C, W) == 0
                seen.add(log[-1][:-1])
                V = W | {len(W) + 1: 0, len(W) + 2: 0}
                assert [score(force(C, wire(K, e, v)), V) for v in range(3)] == [
                    1,
                    0,
                    1,
                ]
                if d == 5 and e == 4:
                    D = Selector(V, force(C, key), seed - 37)
                    j = 2 * len(V)
                    assert D.variables[j : j + 2] == bytes((38 - seed, seed - 37))
                    probe(Field(D.Q), D)
                    markers.append(D.variables[j + 1])
            assert len(seen) == 1
            print("grid", seed, d, len(C), keys, seen.pop(), flush=True)
    calls(packet(), markers)


if __name__ == "__main__":
    controls()
    compact()
    actual()
