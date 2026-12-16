"""Recover the two closure clauses on each path, then try either
scope parity or covered parity equations. Input is just (H, signed history).
"""

from itertools import combinations

from choosing_a_pair_without_finding_a_propagation_witness import (
    affine_rows,
    pivots,
    reduce_bit,
)
from choosing_one_pair_on_a_fixed_matching_of_positive_triples import (
    avoid,
    clause,
    holds,
    matching,
)
from reading_enough_signs_for_one_safe_prohibition import ends, resolve


def decode(H, J):
    # All joins precede the links and have two zeros. First link is 10.
    first = next(i for i, b in enumerate(J) if b[2:] != (0, 0))
    q = H + first - len(J)
    assert 2 <= q and 6 * q <= H
    live = {}
    paths = {}
    i = first
    for name in range(1, q + 1):
        k = 6 * name - 5
        P = [k]
        while P[-1] != -k - 5:
            a, b = ends(J[i])
            i += 1
            if b == P[-1]:
                a, b = b, a
            assert a == P[-1] and 1 <= abs(b) <= H
            P.append(-b)
        assert (
            len(P) >= 6
            and P[:3] == [k, k + 3, k + 4]
            and P[-3:] == [-k - 1, -k - 2, -k - 5]
        )
        for a in P:
            assert abs(a) not in live
            live[abs(a)] = name if a > 0 else -name
        paths[name] = P
    assert len(live) == H and i == len(J)
    bars = []
    used = set()
    for b in J[:first]:
        x, y = ends(b)
        assert -x <= 6 * q and -y <= 6 * q and (-x % 6) in (0, 1) and (-y % 6) in (0, 1)
        a, c = live[-x], live[-y]
        assert abs(a) < abs(c) and (abs(a), abs(c)) not in used
        used.add((abs(a), abs(c)))
        bars.append((a, c))
    rows = [tuple(live[x] for x in R) for R in matching(H)[2 * q :]]
    return paths, live, bars, rows


def linked(q, bars):
    """The construction promises the exact missing list. Check by requiring
    its directed implications have already been closed, ignoring identities."""
    image = {i: {i} for i in range(-q, q + 1)}
    for a, b in bars:
        image[-a].add(b)
        image[-b].add(a)
    for i, L in image.items():
        assert -i not in L or i == 0
        assert all(image[j] <= L for j in L)
    return {(abs(a), abs(b)) for a, b in bars}


def clean(rows):
    return [tuple(dict.fromkeys(R)) for R in rows if not any(-x in R for x in R)]


def answer(H, J, width=0, log=None):
    P, owner, bars, raw = decode(H, J)
    q = len(P)
    bad = linked(q, bars)
    assert all(len(p) > width for p in P.values())
    chosen = next((i, j) for i, j in combinations(P, 2) if (i, j) not in bad)
    edge = P[chosen[0]][0] - 1, P[chosen[1]][0] - 1
    rows = clean(raw)
    M = pivots(affine_rows(rows + bars))
    if 0 in M:
        return
    form = {i: reduce_bit(M, 1 << i) for i in P}
    # A linear observation is useful even if the default solution is wrong.
    saves = {}
    for i, x in form.items():
        v = x >> 1
        if not v:
            for j in P:
                if i != j and (min(i, j), max(i, j)) not in bad:
                    move = avoid(P[i][0] * (1 - 2 * (x & 1)), P[j][0])
                    if log is not None:
                        log.append(("unit", len(M)))
                    return move
        if v in saves:
            j = saves[v]
            if (j, i) not in bad:
                if log is not None:
                    log.append(("pair", len(M)))
                return avoid(P[j][0], P[i][0] * (2 * ((x ^ form[j]) & 1) - 1))
        saves[v] = i
    values = {i: x & 1 for i, x in form.items()}
    method = "free"
    if not holds(tuple(values[i] for i in P), rows + bars):
        assert not bars
        count = 0
        for r in raw:
            if r != (-count - 1, count + 1, count + 1):
                break
            count += 1
        assert count >= 1
        values = resolve(rows, count)
        method = "cover"
    y = tuple(values[abs(owner[i])] ^ int(owner[i] < 0) for i in range(1, H + 1))
    move = (*edge, 1 - y[edge[0]], y[edge[1]])
    assert holds(y, matching(H)) and holds(y, [clause(*b) for b in (*J, move)])
    if log is not None:
        log.append((method, len(M)))
    return move


def read(H, J, width=0, log=None):
    """Python assertions enabled. A refusal carries no negative meaning."""
    try:
        return answer(H, J, width, log)
    except (AssertionError, StopIteration, KeyError, IndexError, TypeError, ValueError):
        return None
