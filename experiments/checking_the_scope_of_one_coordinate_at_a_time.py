"""Two robust copies, one eligible move. Test real assignments and their recovery."""

from collections import Counter
from itertools import chain, combinations, product
from random import Random

from choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations import (
    act,
    check,
    rule,
)
from recovering_a_source_word_from_one_unary_change import (
    Robust,
    Seal,
    dot,
    pair_instance,
    valid,
)


def renamed(F, A, H, seed):
    r = Random(seed)
    names = list(range(1, H + 1))
    r.shuffle(names)
    names = [0] + [r.choice((-x, x)) for x in names]

    def image(rows):
        for row in rows:
            a = [names[abs(i)] * (1 - 2 * (i < 0)) for i in row]
            r.shuffle(a)
            yield tuple(a)

    Y = list(image(F))
    r.shuffle(Y)
    return Y, list(image(A)), names


def observation(D, x, wire):
    """Affine function of the log-many auxiliary bits after fixing x."""
    if wire <= D.n:
        return 0, x[wire]
    for r, i in D.forms.items():
        if i == wire:
            return r, 0
    for (j, r), i in D.masked.items():
        if i == wire:
            return r, x[j]
    A = {D.forms[1 << l]: 1 << l for l in range(D.k)}
    for (i, j, b), (z, u) in D.read.items():
        if z != wire:
            continue
        if i in A:
            return u ^ (A[i] if x[j] else 0), b & x[j]
        return u, (x[i] ^ b) & x[j]
    raise AssertionError


def realize(D, make, chosen):
    """Build one actual solution post hoc for at most two observations.
    These tests can use the source. The chooser itself gets only clauses.
    """
    T = [(i, b) for i, b in chosen if i <= D.n]
    for forced in (
        T,
        *([T + [(i, b)] for i in range(1, D.n + 1) for b in range(2)] if not T else []),
    ):
        x = make(dict(forced))
        A = [(*observation(D, x, i), b) for i, b in chosen]
        for t in range(1 << D.k):
            if all((dot(t, v) ^ u) == b for v, u, b in A):
                w = D.apply(x, t)
                assert all(w[i] == b for i, b in chosen) and valid(D.F, w)
                return w, x, t
    raise AssertionError("need second private bit")


def printed(D, make, seed, large):
    H, Q, L = pair_instance(D)
    N = D.N
    F, A, M = renamed(Q, L, H, seed)
    sizes = (H, len(Q), len(L))
    del Q, L
    # Public core. Both endpoints of the last prohibition are in
    # history, all other active names occur just in F.
    live = {abs(p) for r in F for p in r}
    bad = frozenset(map(abs, A[-1]))
    head = sorted(live)[:3]

    def neighbour(i):
        if i in live:
            return next(j for j in head if j != i and frozenset((i, j)) != bad)

    E = (
        neighbour
        if large
        else [e for e in combinations(sorted(live), 2) if frozenset(e) != bad]
    )
    move, P = rule(F, A, E)
    assert check(chain(F, A), P, move)
    i, j, a, b = move
    assert i in live and j in live and {i, j} != bad
    assert sum(abs(v) != u for u, v in P.items()) == 2 * len(D.J)
    assert all(abs(P[abs(v)]) == u and (P[abs(v)] < 0) == (v < 0) for u, v in P.items())
    back = {abs(M[u]): u for u in range(1, 2 * N + 1)}
    transitions = []
    for x, y in product(range(2), repeat=2):
        asked = [[], []]
        for site, val in ((i, x), (j, y)):
            t = back[site]
            asked[(t - 1) // N].append(((t - 1) % N + 1, val ^ (M[t] < 0)))
        # Set an unrequested key to zero on the other copy.
        for T in sorted(asked, key=len):
            if all(k != 1 for k, _ in T) and len(T) < 2:
                T.append((1, 0))
                break
        else:
            raise AssertionError
        vals = [realize(D, make, T)[0] for T in asked]
        w = {
            abs(M[t]): (M[t] < 0)
            ^ int(t <= 2 * N and vals[(t - 1) // N][1 + (t - 1) % N])
            for t in range(1, H + 1)
        }
        assert valid(F, w) and valid(A, w) and (w[i], w[j]) == (x, y)
        v = act(P, w)
        assert valid(F, v) and valid(A, v) and (v[i], v[j]) != (x, y)
        if (x, y) == (a, b):
            assert (v[i], v[j]) != (a, b)
        transitions.append(2 * v[i] + v[j])
    assert sorted(transitions) == list(range(4))
    print(
        "reader",
        D.n,
        D.N,
        D.k,
        sizes,
        seed,
        move,
        sum(v == -u for u, v in P.items()),
        sum(abs(v) != u for u, v in P.items()) // 2,
        transitions,
        flush=True,
    )


class Direct:
    G = ((1, -2, 3),)

    @staticmethod
    def decode(w):
        return w


def witnesses():
    return [
        dict(enumerate(w, 1))
        for w in product(range(2), repeat=4)
        if valid(Direct.G, dict(enumerate(w, 1)))
    ]


def make_small(T):
    return next(w for w in witnesses() if all(w[i] == b for i, b in T.items()))


def tiny():
    D = Seal(4, range(1, 5), Direct.G)
    words = []
    for x in witnesses():
        A = [observation(D, x, i) for i in range(1, D.N + 1)]
        for r in range(1 << D.k):
            w = D.apply(x, r)
            assert valid(D.F, w)
            assert all(w[i] == (dot(r, v) ^ u) for i, (v, u) in enumerate(A, 1))
            words.append((x, r, w))
    assert len({tuple(w.values()) for x, r, w in words}) == len(words)
    counts = []
    for i, j in combinations(range(1, D.N + 1), 2):
        ct = Counter((w[i], w[j]) for _, _, w in words)
        assert len(ct) == 4
        counts.append(min(ct.values()))
    changes = 0
    hist = Counter()
    for x, r, w in words:
        for y, s, z in words:
            if (x, r) == (y, s):
                continue
            delta = tuple(i for i, v in w.items() if z[i] != v)
            hist[delta] += 1
            table = {i: (v ^ z[i], 1 ^ v ^ z[i]) for i, v in w.items()}
            constants = {i: (v, v) for i, v in z.items()}
            for i in D.triggers:
                if z[i] == w[i]:
                    continue
                changes += 1
                for f in (table, constants):
                    assert D.guess(f, i, w[i], r, s) == y
            if len(delta) % 5 == 0:
                assert D.extract(table, Direct())
    print(
        "one block",
        D.N,
        len(words),
        len(counts),
        min(counts),
        len(hist),
        max(hist.values()),
        changes,
        flush=True,
    )
    for seed in (37, 38):
        printed(D, make_small, seed, False)


def shares():
    # Test the extension of a same-chain pattern for each length-nine
    # falsifier and every full seed giving the original true literal.
    R = Robust(3, [(1, -2, 3)])
    assert len(R.J) == 13 and R.n == 393 and len(R.chains) == 64
    base = []
    for v in product(range(2), repeat=3):
        w = dict(enumerate(v, 1))
        if valid(R.G, w):
            x = R.extend(w)
            count = 0
            for L, S in R.chains:
                if S[0] not in R.J:
                    continue
                if x[abs(L[0])] != (L[0] < 0) and x[abs(L[-1])] != (L[-1] < 0):
                    for b in (0, 1):
                        y = x | dict.fromkeys(S, b)
                        assert valid(R.rows, y)
                    count += 1
            assert count == 1
            base.append(w)
    rng = Random(37)
    for _ in range(256):
        j, k = rng.sample(range(1, R.n + 1), 2)
        R.extend(rng.choice(base), {j: rng.randrange(2), k: rng.randrange(2)})
    print("primary", R.n, len(R.J), len(base), len(R.rows), flush=True)
    D = Seal(R.n, R.J, R.rows)
    for seed in (37, 38):
        printed(D, lambda T: R.extend(base[0], T), seed, True)


if __name__ == "__main__":
    tiny()
    shares()
