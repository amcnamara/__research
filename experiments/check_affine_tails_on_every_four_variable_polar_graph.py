"""Finite verification of the graphic basis implication. All sets on four bits."""
from collections import Counter
from itertools import combinations


def masks(words):
    S = {0}
    for x in words:
        S |= {x ^ y for y in S}
    return S


def atoms(mask, axes):
    group = {}
    for i in range(16):
        if mask >> i & 1:
            group[i & axes] = group.get(i & axes, 0) | (1 << i)
    return group


def verify(mask, N, edges, all_forms, reverse):
    # Reference state above a top fiber is picked using the very same total
    # order in every class. No enumeration of charts or binary clauses.
    def covers(i, j):
        return (N[j]-{i}) <= N[i]
    n = range(4)
    y = [None]*4
    for i in n:
        C = {j for j in n if covers(i, j) and covers(j, i)}
        T = {j for j in N[i]-C if covers(j, i)}
        if not N[i] & C:
            C = {i}
        if min(C) != i:
            continue
        top = sum(1 << j for j in T)
        big = top+sum(1 << j for j in C)
        parts = atoms(mask, big)
        upper = atoms(mask, top)
        assert len(upper) == len(T)+1 and len(parts) == len(T)+len(C)+1
        for hit in upper.values():
            first = hit.bit_length()-1 if reverse else (hit & -hit).bit_length()-1
            del parts[first & big]
        for j, atom in zip(sorted(C), sorted(parts.values()), strict=True):
            y[j] = all_forms[atom]
    assert len(masks([65535, *y])) == 32
    accepted = 65535
    for i, j in edges:
        # Each pair has exactly one missing corner.
        cells = [(y[i] ^ a) & (y[j] ^ b) for a in (0, 65535) for b in (0, 65535)]
        missing, = (cell for cell in cells if not cell & mask)
        accepted &= ~missing
    assert accepted == mask
    return tuple(y)


def test():
    n = range(4)
    X = [sum(1 << u for u in range(16) if u >> i & 1) for i in n]
    aff = masks([65535, *X])
    pairs = list(combinations(n, 2))
    result = Counter()
    for S in range(1 << 16):
        onS = {x & S: x for x in aff}
        if len(onS) != 32:
            continue
        E = {e: onS[(X[e[0]] & X[e[1]]) & S] for e in pairs if (X[e[0]] & X[e[1]]) & S in onS}
        solution = 65535
        for (i, j), f in E.items():
            solution &= ~(f ^ (X[i] & X[j]))
        if solution != S:
            continue
        # The six pair columns modulo affine rows have no further dependency.
        F = [X[i] & X[j] & S for i, j in pairs if (i, j) not in E]
        if len(masks([S, *[x & S for x in X], *F])) != 1 << (5+len(F)):
            continue
        # A surviving case is the full solution set of its graphic reductions.
        # Any extra low consequence of saturation would vanish there as well.
        indep = [a for a in range(16) if not any(a >> i & 1 and a >> j & 1 for i, j in E)]
        assert len(indep) == S.bit_count()
        mon = [sum(1 << i for i in range(16) if (i & a) == a and S >> i & 1) for a in indep]
        assert len(masks(mon)) == 1 << len(mon)
        N = [{j for j in n if tuple(sorted((i, j))) in E} for i in n]
        for (i, j), f in E.items():
            for k in n:
                if k in (i, j) or (f & 1) == (f >> (1 << k) & 1):
                    continue
                assert {i, j} <= N[k]
                assert (N[i] | N[j])-{k} <= N[k]
        extra = any(f not in masks([65535, X[i], X[j]]) for (i, j), f in E.items())
        result['tails' if extra else 'plain'] += 1
        left = verify(S, N, E, onS, False)
        right = verify(S, N, E, onS, True)
        result['order changed'] += int(left != right)
    assert result == {'tails':3152, 'plain':2153, 'order changed':5305}
    print(result)


if __name__ == '__main__':
    test()
