"""A literal substitution on the Boolean targets with a short clause check.

No name map or partition is supplied. See the adjacent signed tests for
generation and the distinction between successive copies and a permutation.
A failed test is inconclusive. Positions are one-based.
"""

from collections import defaultdict


def apply(P, x):
    return P.get(abs(x), abs(x)) * (1 if x > 0 else -1)


def image(P, w):
    return {i: w[abs(x)] ^ (x < 0) for i in w if (x := P.get(i, i))}


def chain_pairs(rows, history):
    """Find the long paths in the binary history. Their two ends have
    different incidence counts. A majority gate orients all three inputs.
    """
    edges = defaultdict(list)
    for x, y in history:
        edges[abs(x)].append((x, y))
        edges[abs(y)].append((y, x))
    ends = {i: [] for i in edges if len(edges[i]) == 1}
    for row in rows:
        for x in row:
            if abs(x) in ends:
                ends[abs(x)].append(row)
    covers = []
    used = set()
    for i, F in ends.items():
        if len(F) != 8:
            continue
        path = []
        prev = 0
        j = i
        while True:
            if j in used or len(edges[j]) > 2:
                return
            used.add(j)
            forward = [(x, y) for x, y in edges[j] if abs(y) != prev]
            if not forward:
                break
            if len(forward) != 1:
                return
            x, y = forward[0]
            if not path:
                path.append(-x)
            if path[-1] != -x:
                return
            path.append(y)
            prev, j = j, abs(y)
        if len(path) < 3 or j not in ends or len(ends[j]) != 2:
            return
        # Maj in signed labels. Rows with +out carry the negatives of
        # pairs of inputs. The two closing rows use the other endpoint.
        heads = frozenset(
            -x
            for row in F
            if path[0] in row and -path[-1] not in row
            for x in row
            if x != path[0]
        )
        if len(heads) != 3 or len(set(map(abs, heads))) != 3:
            return
        covers.append((path, heads))
    if not covers or len(covers) % 2:
        return
    covers.sort(key=lambda C: len(C[0]))
    return covers


def proposed(covers):
    """A path one step too short drops the far end, a path one step
    too long repeats it. Infer the root map by intersecting mate triples.
    """
    possible = {}
    P = {}
    for k, (path, R) in enumerate(covers):
        other, S = covers[k ^ 1]
        if abs(len(path) - len(other)) != 1:
            return
        for x in R:
            possible.setdefault(x, set(S)).intersection_update(S)
        for j, y in enumerate(path):
            P[abs(y)] = other[min(j, len(other) - 1)] * (1 if y > 0 else -1)
    if not all(len(T) == 1 for T in possible.values()):
        return
    for x, T in possible.items():
        if abs(x) in P:
            return
        P[abs(x)] = next(iter(T)) * (1 if x > 0 else -1)
    return P


def checked(rows, history, P, move):
    """Test direct substitutions by clause membership or one resolution
    with an existing binary implication. Verify the new clause under the pins.
    """
    i, j, a, b = move
    if i >= j or a not in (0, 1) or b not in (0, 1):
        return
    w = {i: a, j: b}
    if not any(
        abs(t) in w and (w[abs(t)] ^ (t < 0)) != w[z] for z in w if (t := P.get(z, z))
    ):
        return
    names = {abs(x) for F in (rows, history) for row in F for x in row}
    if not P.keys() <= names or any(abs(x) not in names for x in P.values()):
        return
    base = {tuple(sorted(r)) for F in (rows, history) for r in F}
    imply = defaultdict(list)
    for r in base:
        if len(r) == 2:
            x, y = r
            imply[-x].append(y)
            imply[-y].append(x)
    direct = taut = res = 0
    for r in base:
        target = {apply(P, x) for x in r}
        if tuple(sorted(target)) in base:
            direct += 1
        elif any(-x in target for x in target):
            taut += 1
        # For each target literal x look for a prior clause with y
        # instead of x, together with y -> x (equivalently -x -> -y).
        elif any(
            tuple(sorted((target - {x}) | {-z})) in base
            for x in target
            for z in imply.get(-x, ())
        ):
            res += 1
        else:
            return
    return direct, taut, res


def rule(rows, history, eligible):
    """Eligible is either an iterable of unordered pairs or a membership test."""
    if not (C := chain_pairs(rows, history)) or not (P := proposed(C)):
        return
    if not callable(eligible):
        eligible = set(eligible).__contains__
    for i in sorted(P):
        j = abs(P[i])
        if i < j and abs(P.get(j, 0)) == i and eligible((i, j)):
            move = i, j, 0, int(P[i] > 0)
            if stats := checked(rows, history, P, move):
                return move, P, stats
            return


def as_given(D, Z, J, table, eligible, tuples, earlier):
    from choosing_a_pair_without_finding_a_propagation_witness import forbidden
    from keeping_one_unseen_release_in_the_ternary_strip import identify
    from recovering_the_clause_matrix_of_a_single_ternary_strip import recover

    R = recover(D)
    if not R or not (data := identify(R.program)):
        return
    back = {key: p for p, key in table.items()}
    A = [forbidden(i + 1, j + 1, u, v) for i, j, u, v in map(back.get, J)]
    answer = rule(data[0].M.rows, A, ((i + 1, j + 1) for i, j in eligible))
    if answer:
        (i, j, a, b), _, _ = answer
        return i - 1, j - 1, a, b
