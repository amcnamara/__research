"""Remove an entire alternating circuit before separating two arc readings."""

import finding_a_cover_by_one_ternary_equation_per_square as f
from choosing_a_signed_arc_with_one_condition_on_six_terminals import read as acquire


def circuits(P):
    mate = {}
    for x, y, z, t in P:
        for a, b in [(x, y), (z, t)]:
            mate.setdefault(a, []).append(b)
            mate.setdefault(b, []).append(a)
    seen = set()
    for a in mate:
        if a in seen:
            continue
        Q = [a]
        seen.add(a)
        for j in Q:
            for k in mate[j]:
                if k not in seen:
                    Q.append(k)
                    seen.add(k)
        yield set(Q)


def remove(P, e, g, v, log, limit=None):
    if e == g:
        return False
    base = []
    L = []
    for R in P:
        x, y, z, t = (f.L(j + 1) for j in R)
        base.append(f.total(x, y, z[::-1], t[::-1]))
        L.append([f.plus(x, y[::-1]), f.plus(z, t[::-1])])
    base.append(f.total(f.L(e + 1), f.L(g + 1, -1), f.L(0, -v)))
    for Z in sorted(circuits(P), key=len, reverse=True):
        A = base + [f.L(j + 1) for j in sorted(Z)]
        if f.solution(A) is None:
            continue
        M = [line for R, pair in zip(P, L) if Z.isdisjoint(R) for line in pair]
        I, path = f.choose(A, M)
        log.append((len(Z), len(M) // 2, len(I), path[0], len(path) - 1))
        if len(I) * 2 != len(M):
            continue
        sol = f.solution(A + [M[i] for i in I])
        assert sol
        d = f.value(f.L(g + 1), sol)
        X = {j: (f.value(f.L(j + 1), sol) - d) % 3 for R in P for j in R[2:]}
        assert X[e] == v and X[g] == 0
        assert all(
            (X[x] + X[y] - X[z] - X[t]) % 3 == 0 and (X[x] == X[y] or X[z] == X[t])
            for x, y, z, t in P
        )
        return X
    return None


def read(C, literal, log=None):
    return acquire(C, literal, log, backend=remove)
