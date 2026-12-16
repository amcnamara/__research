"""A conditional SAT caller with a fixed positive matching and no fixed sites.

A call uses only the width and chronological signed pairs. Closure triples
in the body have the same layout on each path. No extra choice is handed to
the rule. Zero-based ban indices and one-based signed logical literals.
"""

from itertools import combinations, pairwise
from math import comb, isqrt

from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    Call,
    avoid,
    clause,
    holds,
    list_up_to,
    matching,
    pairs,
    rounds,
    shrink,
)


def cliques(reps, tables, t):
    return [
        P
        for P in combinations(reps, t)
        if all(len(tables[e]) == 4 for e in combinations(P, 2))
    ]


def simplify(F, fixed, lit):
    """Delete tautologies and satisfied clauses. Repeat a last active literal
    on short clauses. A remaining empty clause ends this branch."""
    result = []
    for row in F:
        if any(fixed.get(abs(x)) == (x > 0) for x in row):
            continue
        d = list(
            dict.fromkeys(
                lit[abs(x)] * (1 if x > 0 else -1) for x in row if abs(x) not in fixed
            )
        )
        if not d:
            return
        if not any(-x in d for x in d):
            result.append(tuple(d + [d[-1]] * (3 - len(d))))
    return result


def least(bank, width, t):
    """A minimum path length. The lower bound uses a clique of size t."""
    size = max(6, width + 1, (bank - 1).bit_length() + 2)
    while (size + 1) ** (t - 1) < bank:
        size += 1
    return size


def dimensions(n, m, bank, width, t, *, raw=False):
    # This finite implementation also allows the earlier 18*s^2 matching.
    size = least(bank, width, t)
    total = 3 * m + 3 * n * ((size + 2) // 3)
    base = 4608 if raw else 18
    return base * (isqrt((max(1, total) - 1) // base) + 1) ** 2


def construct(reps, tables, fixed, lit, S, H, size):
    """All absent settings first, even consequences. Then any path order.
    The two end triples interleave low and high positions."""
    q = len(reps)
    rows = iter(matching(H))
    paths = {x: [] for x in range(1, q + 1)}
    ends = {}
    for x in paths:
        a, b, c = next(rows)
        d, e, f = next(rows)
        ends[x] = [a, d, e], [-b, -c, -f]
    for R in S:
        for a, i in zip(R, next(rows), strict=True):
            paths[abs(a)].append(i if a > 0 else -i)

    def extra(x, row):
        i, j, k = row
        paths[x].extend([i, j, -k])

    for x, inside in paths.items():
        while len(inside) + 6 < size:
            extra(x, next(rows))
    for i, row in enumerate(rows):
        extra(1 + i % q, row)

    owner = {}
    links = []
    for x, inside in paths.items():
        P = [*ends[x][0], *inside, *ends[x][1]]
        paths[x] = P
        owner.update({abs(s): x if s > 0 else -x for s in P})
        links.extend((a, -b) for a, b in pairwise(P))
    joins = []
    for i, j in combinations(reps, 2):
        T = tables[i, j]
        assert len(T) >= 3
        for a, b in pairs:
            if (a, b) not in T:
                joins.append((-abs(paths[lit[i]][-a]), -abs(paths[lit[j]][-b])))
    J = [avoid(*p) for p in joins + links]
    assert len(owner) == H and len(J) == H - q + len(joins)
    return Call(H, J, owner, reps, paths, fixed, {}, links, joins, lit)


def search(n, F, rule, *, bank=1, width=0, t=3, H=None, log=None):
    """Use a separately clocked rule. Verify every returned word even if it
    fails. Like the original experiment, None is inconclusive without safety."""
    assert n >= 0 and bank >= 1 and width >= 0 and t >= 2
    assert all(0 <= len(R) <= 3 and all(0 < abs(a) <= n for a in R) for R in F)
    if H is None:
        H = dimensions(n, len(F), bank, width, t)
    size = least(bank, width, t)
    assert H % 18 == 0 and isqrt(H // 2) ** 2 == H // 2
    assert H >= 3 * len(F) + 3 * n * ((size + 2) // 3)
    if log is None:
        log = []
    cap = 1 + sum(comb(n, i) for i in range(t - 1))
    nodes = [(0, [])]
    visits = 0
    # At a fixed depth no surviving (t-1)-clique is used twice.
    splits = 0
    while nodes:
        depth, A = nodes.pop()
        visits += 1
        assert visits <= 1 + 2 * n * comb(n, t - 1)
        for _ in range(1 + 2 * n * n):
            short, prof = rounds(n, A, bank)
            if short:
                row, W = short
                for x in W:
                    if holds(x, F):
                        log.append(("early", depth, row))
                        return x
                A.append(row)
                log.append(("short", depth, row))
                continue
            if not prof:
                log.append(("dead", depth))
                break
            fixed, lit, reps, _ = shrink(*prof)
            tables = prof[1]
            S = simplify(F, fixed, lit)
            if S is None:
                log.append(("empty", depth))
                break
            see = {i for P in cliques(reps, tables, t) for i in P}
            if not see:
                # No t-clique, use dimension at most t-1.
                limit = cap + comb(n, t - 1)
                W = list_up_to(n, A, limit)
                assert len(W) < limit
                log.append(("end", depth, len(W)))
                y = next((x for x in W if holds(x, F)), None)
                if y is not None:
                    return y
                break
            if len(see) != len(reps):
                i = next(i for i in reps if i not in see)
                log.append(
                    (
                        "split",
                        depth,
                        i,
                        tuple(reps),
                        tuple(cliques(reps, tables, t - 1)),
                    )
                )
                nodes.extend((depth + 1, A + [(a, a)]) for a in (-i, i))
                splits += 1
                assert splits <= n * comb(n, t - 1)
                break
            C = construct(reps, tables, fixed, lit, S, H, size)
            move = rule(H, tuple(C.history))
            if (
                type(move) is not tuple
                or len(move) != 4
                or any(type(v) is not int for v in move)
                or move[2:] not in pairs
                or not 0 <= move[0] < move[1] < H
            ):
                log.append(("stop", depth))
                break
            i, j = move[:2]
            if abs(C.owner[i + 1]) == abs(C.owner[j + 1]):
                log.append(("stop", depth))
                break
            cut = C.pull(move)
            if len(tables[cut[0] + 1, cut[1] + 1]) != 4:
                log.append(("stop", depth))
                break
            A.append(clause(*cut))
            log.append(("call", depth, len(reps), len(C.joins), move, cut))
        else:
            raise AssertionError("no projection was lost")
