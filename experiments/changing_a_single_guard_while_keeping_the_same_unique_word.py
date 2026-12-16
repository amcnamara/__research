"""One literal defeats the merge even with the implication graph split."""

from random import Random

import choosing_the_next_pair_from_unfinished_signed_clauses as path
import testing_one_redundant_clause_on_the_current_signed_history as comp
import testing_the_active_choice_against_a_hidden_pigeon_collision as G


def two(n, r, s, rng):
    names = [[1, 0] + [rng.randrange(2) for _ in range(r - 2)] for _ in range(2)]
    arms = [G.make(n, i, 1, rng, names[i] + names[1 - i]) for i in range(2)]
    C, w, D = G.link(arms)
    private = [sorted(dom - D[1 - i]) for i, dom in enumerate(D)]
    left, right = private
    # First private sites are y; activations start after y and the graph.
    z = left[2 * r + 3 * (n + 1)]
    t = right[2 * r + 3 * (n + 1)]

    def active(i):
        return i if w[i - 1] else -i

    u, v = active(left[0]), active(right[0])
    assert w[z - 1] and w[t - 1]
    new = (*C, ((1 if s else -1) * z, -v, u))
    assert G.verifies(new, w)
    assert all(set(map(abs, c)) != {z, abs(u), abs(v)} for c in C)
    return list(new), w, D, z, t, u, v


def check(n, r, s, seed, raw):
    rng = Random(seed)
    C, w, D, z, t, u, v = two(n, r, s, rng)
    k = len(w)
    A = G.Trials(k, C)
    starters = [z if not s else -z, v if not s else -v, u if not s else -u]
    example = A.push(starters, A.start)
    assert example is not None
    if s:
        assert -z in example and -t in example
    else:
        assert set(map(abs, example)) == D[0] | {abs(v)}
    for S in A.all():
        if z in S and t in S:
            raise AssertionError("both active in one seed")
    winners = A.collect()
    if s:
        assert any(-z in S and -t in S for S in winners)
    else:
        assert {frozenset(map(abs, S)) for S in winners} == {
            frozenset(D[0] | {abs(v)}),
            frozenset(D[1]),
        }
    if not raw:
        C, w, D = G.shuffle(C, w, D, rng)
    log = []
    got = comp.solve(k, C, log)
    assert log[0][1:3] == (2, 0)
    assert got == (None if s else (None, w))
    if raw:
        T = path.Calls(k, C)
        assert w[:2] == (1, 0)
        j, B = path.decode(T.H, 2, T.run(2))
        assert j == k and B == C
        Y, ok = path.labels(j, B, T.t, comp.solve)
        assert ok == bool(1 - s)
        if ok:
            assert G.verifies(T.P, {i: b ^ w[0] for i, b in Y.items()})
        hit = path.edge(T.D, 2, Y.get(1, 0))
        assert hit == (1, T.D + 1, 1 - s, 1)
        print(
            "actual", s, k, len(C), T.H, T.queries, z, t, u, v, hit, log[0], flush=True
        )
    else:
        print("renamed", n, r, seed, s, k, len(C), log[0], flush=True)


if __name__ == "__main__":
    for s in range(2):
        check(3, 2, s, 37, True)
        for i in [37, 38]:
            check(3, 2, s, i, False)
            check(6, 5, s, i, False)
