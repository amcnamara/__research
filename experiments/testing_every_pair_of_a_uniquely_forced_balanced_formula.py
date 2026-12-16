"""The balance and selection tests work on the decoded target rows.
The small cases do not assert the asymptotic expansion bound.
"""

from collections import Counter
from itertools import combinations, product
from math import isqrt
from random import Random

from checking_the_scope_of_one_coordinate_at_a_time import renamed
from choosing_a_pair_without_finding_a_propagation_witness import choose, pivots
from choosing_one_safe_pair_from_the_signed_occurrence_graph import (
    apply,
    decoded,
    graph,
    recover_word,
    trial,
)


def triples(n, R, h, seed, *, linear=False):
    """Forbidden triples. Codes 0,1,2 refer to the three options at a vertex.
    Generate either random layers or deterministic linear scopes for finite tests.
    """
    rnd = Random(seed)
    V = range(n)
    used = set()

    def match():
        if linear:
            for _ in range(10000):
                a, b = rnd.sample(range(1, n), 2)
                diffs = {min(i % n, -i % n) for i in (a, b, a - b)}
                if linear == "scopes":
                    keys = {tuple(sorted((i, (i + a) % n, (i + b) % n))) for i in V}
                    if len(keys) == n and not used & keys:
                        used.update(keys)
                        return [(i, (i + a) % n, (i + b) % n) for i in V]
                    continue
                if len(diffs) == 3 and max(diffs) * 2 < n and not used & diffs:
                    used.update(diffs)
                    return [(i, (i + a) % n, (i + b) % n) for i in V]
            raise ValueError("space for differences")
        while True:
            p = rnd.sample(V, n)
            q = rnd.sample(V, n)
            if all(len({i, j, k}) == 3 for i, j, k in zip(V, p, q, strict=True)):
                return list(zip(V, p, q, strict=True))

    def layer():
        if linear:
            for _ in range(10000):
                a, b = rnd.sample(range(1, n), 2)
                if linear == "scopes":
                    p = rnd.sample(V, n)
                    keys = {tuple(sorted(p[i : i + 3])) for i in range(0, n, 3)}
                    if not used & keys:
                        used.update(keys)
                        return sorted(keys)
                    continue
                diffs = {min(i % n, -i % n) for i in (a, b, a - b)}
                if (
                    a % 3 == 1
                    and b % 3 == 2
                    and len(diffs) == 3
                    and max(diffs) * 2 < n
                    and not used & diffs
                ):
                    used.update(diffs)
                    return [(i, (i + a) % n, (i + b) % n) for i in range(0, n, 3)]
            raise ValueError("no disjoint-triples layer")
        p = rnd.sample(V, n)
        return [p[i : i + 3] for i in range(0, n, 3)]

    out = []
    for c in (1, 2):
        for _ in range(R):
            out.extend(((i, c), (j, 0), (k, 0)) for i, j, k in match())
        for _ in range(3 * R):
            out.extend(((i, c), (j, c), (k, c)) for i, j, k in layer())
    for _ in range(h):
        out.extend(((i, 0), (j, 1), (k, 2)) for i, j, k in match())
    group = Counter(p for t in out for p in t)
    assert len(group) == 3 * n and set(group.values()) == {4 * R + h}
    if linear == "scopes":
        assert len({tuple(sorted(i for i, c in T)) for T in out}) == len(out)
    elif linear:
        assert (
            max(
                Counter(
                    tuple(sorted((i, j)))
                    for T in out
                    for (i, _), (j, _) in combinations(T, 2)
                ).values()
            )
            == 1
        )
    return out


def make(n, rows, plant):
    def name(i, t):
        return 1 + 3 * i + (plant[i] + t) % 3

    groups = [(1 + 3 * i, 2 + 3 * i, 3 + 3 * i) for i in range(n)]
    F = groups + [tuple(-name(i, t) for i, t in C) for C in rows]
    H = 2 * (isqrt((len(F) - 1) // 2) + 1) ** 2
    assert H >= 3 * n
    A = [(-d, v) for d in range(3 * n + 1, H + 1) for v in groups[d % n]]
    A.extend((-a, -b) for G in groups for a, b in combinations(G, 2))
    answer = dict.fromkeys(range(1, H + 1), 0)
    answer.update({name(i, 0): 1 for i in range(n)})
    return H, F, A, answer


def xor(F):
    # Odd true literals, including the one-of-three rows.
    T = pivots(
        [(1 ^ (sum(a < 0 for a in C) % 2)) + sum(1 << abs(a) for a in C) for C in F]
    )
    return None if 0 in T else len(T)


def complete(n, T, cap=500000):
    def extend(D):
        nonlocal steps
        steps += 1
        if steps > cap:
            raise RuntimeError("too many nodes")
        while True:
            prev = D.copy()
            for e in T:
                todo = None
                for i, b in e:
                    if D[i] == b:
                        continue
                    if not D[i] & b or todo:
                        break
                    todo = (i, b)
                else:
                    if not todo:
                        return
                    i, b = todo
                    D[i] ^= b
            if prev == D:
                break
        if all(d.bit_count() == 1 for d in D):
            yield tuple(d.bit_length() - 1 for d in D)
            return
        i = min(
            (i for i, d in enumerate(D) if d.bit_count() > 1),
            key=lambda i: D[i].bit_count(),
        )
        for c in range(3):
            if D[i] & (1 << c):
                E = D.copy()
                E[i] = 1 << c
                yield from extend(E)

    T = [[(i, 1 << c) for i, c in e] for e in T]
    steps = 0
    words = list(extend([7] * n))
    return words, steps


def edits(n, T):
    # Only the last neutral layer changes. Exchange two indicators
    # of one group between its two rows. Preserve all incidence counts.
    last = list(T[-n:])
    changed = set()
    for i in range(n):
        j = next(j for j, c in enumerate(last) if (i, 1) in c)
        if not changed & {i, j}:
            _, b, c = last[i]
            a, _, d = last[j]
            last[i] = ((i, 1), b, c)
            last[j] = (a, (i, 0), d)
            changed.update((i, j))
    assert Counter(x for t in last for x in t) == Counter(x for t in T[-n:] for x in t)
    assert changed
    return T[:-n] + last, len(changed)


def pins(n, T):
    # From two fixed labels, each other group loses at most one label.
    dis = {}
    for t in T:
        for a, b, c in ((0, 1, 2), (0, 2, 1), (1, 2, 0)):
            key = tuple(sorted((t[a], t[b])))
            i, v = t[c]
            s = dis.setdefault(key, {})
            assert i not in s
            s[i] = v
    peak = 0
    count = 0
    for i, j in combinations(range(n), 2):
        seen = set()
        for a, b in product(range(3), repeat=2):
            E = dis.get(((i, a), (j, b)), {})
            peak = max(peak, len(E))
            assert i not in E and j not in E
            for r, s in product(range(3), repeat=2):
                seen.add((r, s, r == a, s == b))
        assert len(seen) == 36
        count += 36
    return count, peak


def key(M, a):
    return abs(M[a])


def flip(M, i, b):
    return b ^ (M[i] < 0)


def lex_pair(M, n):
    pos = sorted(range(1, 3 * n + 1), key=lambda i: key(M, i))
    i = pos[0]
    j = next(j for j in pos if (j - 1) // 3 != (i - 1) // 3)
    return i, j


def selected(n, T, R, h, seed, noisy=False, all_four=False):
    H, F, A, answer = make(n, T, [0] * n)
    _, J, M = renamed(F, A, H, seed)
    i, j = lex_pair(M, n)
    p, q = key(M, i), key(M, j)
    el = [(p - 1, q - 1)]
    history = [
        (abs(a) - 1, abs(b) - 1, int(a < 0), int(b < 0))
        if abs(a) < abs(b)
        else (abs(b) - 1, abs(a) - 1, int(b < 0), int(a < 0))
        for a, b in J
    ]
    changes = []
    deg = None
    for u, v in product(range(2), repeat=2) if all_four else [(0, 0)]:
        plant = [0] * n
        for name, want in ((i, u), (j, v)):
            plant[(name - 1) // 3] = ((name - 1) % 3 + int(not flip(M, name, want))) % 3
        H, F, A, answer = make(n, T, plant)
        G, K, N = renamed(F, A, H, seed)
        assert K == J and N == M
        cnt = Counter(lit for clause in G for lit in clause)
        if deg is not None:
            assert cnt == deg
        deg = cnt
        assert len(cnt) == 6 * n and set(cnt.values()) == {1, 4 * R + h}
        perm = {abs(M[i]): flip(M, i, b) for i, b in answer.items()}
        assert trial(perm, G, J)
        assert perm[p] == u and perm[q] == v
        W, B, d = graph(G)
        assert len(W) == 3 * n and d == 2 * (4 * R + h)
        contrast = [3 * (perm[abs(i)] ^ (i < 0)) - 1 for i in W]
        residue = sum(
            y != (2 * R - h) * z
            for y, z in zip(apply(B, contrast), contrast, strict=True)
        )
        assert bool(residue) == noisy
        assert xor(F) is None
        log = []
        if all_four:
            mv = decoded(H, G, history, el, log)
            assert mv == (*el[0], 1 - u, v)
            if n == 30 and noisy:
                # Even with no history or any free choice of dummy values,
                # every active coordinate is fixed on these finite cases.
                w = recover_word(H, G, [])
                assert w and trial(w, G, [])
                assert all(w[key(M, k)] == perm[key(M, k)] for k in range(1, 3 * n + 1))
                fixed = [
                    (p * (1 - 2 * u), key(M, k) * (1 - 2 * perm[key(M, k)]))
                    for k in range(3 * n + 1, H + 1)
                ]
                z = recover_word(H, G, fixed)
                assert z and trial(z, G, fixed)
                assert all(
                    z[key(M, k)] != perm[key(M, k)] for k in range(3 * n + 1, H + 1)
                )
                for a, b in product(range(2), repeat=2):
                    extra = K + [(p * (1 - 2 * a), q * (1 - 2 * b))]
                    result = recover_word(H, G, extra)
                    assert (result is None) == ((a, b) == (u, v))
                    if result:
                        assert result == perm
                # An extra row on three true positions destroys the only
                # active word. The prior proposed witness now fails.
                lost = tuple(-M[i] for i in range(1, 10) if answer[i])
                assert len(lost) == 3 and not trial(perm, [lost], K)
            if u == v == 0:
                assert (
                    choose(
                        G + J,
                        (
                            (key(M, x), key(M, y))
                            for x, y in combinations(range(1, 3 * n + 1), 2)
                            if (x - 1) // 3 != (y - 1) // 3
                        ),
                    )
                    is None
                )
        else:
            assert recover_word(H, G, K, log) == perm
        changes.append((residue, log[0]))
    print("reader", n, seed, H, len(G), len(K), p, q, changes, flush=True)


def certificates():
    # Real and signed local weights, integer numerators. Compare all axes.
    words = list(product(range(3), repeat=3))
    for bad in words:
        # Signed singleton measure, label 2 carries sign minus.
        def w(a):
            return -1 if a == 2 else 1

        def weight(v):
            return w(v[0]) * w(v[1]) * w(v[2])

        def correction(v, bad=bad):
            acc = 1
            for i, j in zip(v, bad, strict=True):
                acc *= int(i == j) - int(i == (j + 1) % 3)
            return acc

        P = {}
        Z = {}
        for a in words:
            d = sum(x != y for x, y in zip(a, bad, strict=True))
            P[a] = 8 - (-1) ** d * 2 ** (3 - d)
            Z[a] = weight(a) - weight(bad) * correction(a)
            assert (P[a] > 0) == (a != bad)
        assert not Z[bad] and sum(P.values()) == 216 and sum(Z.values()) == 1
        for i, j in combinations(range(3), 2):
            for a, b in product(range(3), repeat=2):
                here = [v for v in words if (v[i], v[j]) == (a, b)]
                assert sum(P[v] for v in here) == 24
                assert sum(Z[v] for v in here) == w(a) * w(b)
    print("tables", len(words) ** 2, flush=True)


def earlier(seed):
    from keeping_one_unseen_release_in_the_ternary_strip import Paired
    from releasing_one_vertex_of_a_programmed_matching import Model

    n = 30
    T = triples(n, 3, 24, 14, linear="scopes")
    T, _ = edits(n, T)
    H, F, A, ans = make(n, T, [0] * n)
    # No satisfied source word is handed to the selector.
    G, J, M = renamed(F, A, H, seed)
    p, q = lex_pair(M, n)
    a, b = key(M, p), key(M, q)
    Y = recover_word(H, G, J)
    R = Paired(Model(isqrt(H // 2), G), 1)
    old = []
    for u, v in product(range(2), repeat=2):
        # Unused groups can choose none. Complete each of these target
        # patterns without looking at any active clause.
        w = {key(M, i): flip(M, i, 0) for i in range(1, H + 1)}
        w[a], w[b] = u, v
        assert trial(w, (), J)
        t = [w[i] for i in range(1, H + 1)]
        assert R.whole([1], t)
        assert R.whole([0], t) is False
        old.append((u, v))
    assert R.whole([0], [Y[i] for i in range(1, H + 1)])
    assert Y == {key(M, i): flip(M, i, x) for i, x in ans.items()}
    print(
        "arithmetic",
        R.M.B,
        len(R.M.cnf) + len(R.extra),
        a,
        b,
        old,
        (Y[a], Y[b]),
        flush=True,
    )


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--arithmetic"]:
        earlier(37)
        earlier(38)
        raise SystemExit
    assert len(sys.argv) == 1
    certificates()
    for n, r, h, linear in [
        (12, 2, 18, False),
        (24, 2, 24, "scopes"),
        (30, 3, 24, "scopes"),
        (36, 4, 36, "scopes"),
        (489, 2, 48, True),
    ]:
        T = triples(n, r, h, 14, linear=linear)
        if n < 30:
            W, b = complete(n, T)
            assert len(W) > 1
            print("nonunique", n, len(W), b, flush=True)
            continue
        for U, c in [(T, 0), edits(n, T)]:
            if n < 100:
                W, b = complete(n, U)
                assert W == [(0,) * n]
                print("unique", n, c, b, pins(n, U), flush=True)
            else:
                print("distinct pairs of groups", n, c, len(U), flush=True)
            for seed in (37, 38):
                selected(n, U, r, h, seed, bool(c), n < 100)
