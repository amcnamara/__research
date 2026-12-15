"""Read the two forced absences directly on a signed cover.

The incidence proof uses integer coefficients and is valid over any field.
The free and anchored systems use ternary arithmetic, with distinct names
kept for the two rejoined ports. Run with assertions.
"""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product

import numpy as np

from checking_one_interior_option_against_every_exterior_projection import (
    build, choose, force, score,
)
from choosing_one_signed_cover_by_two_matching_parities import identify
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, buckets
from ternary_cubic_closure_after_the_signed_choice_totals import Closure, reduce_affine


def add(*terms):
    a = Counter()
    for t in terms:
        a.update(t)
    return {k: v for k, v in a.items() if v}


def mul(p, q):
    return add(*({tuple(sorted(i + j)): a * b} for i, a in p.items() for j, b in q.items()))


def minus(p):
    return {i: -v for i, v in p.items()}


def labels(model):
    return [
        s.sites[b.bit_length() - 1] * (-1 if m & b else 1)
        for s, (b, m) in zip(model.source.cores, model.local)
    ]


def implication(P, Q, B, zero, groups, keys):
    """Exhibit the physical unit B_zero = 0 from actual native rows."""
    one = {(): 1}

    def opt(x):
        i = keys[x]
        return {(i,): 1} if i > 0 else {(): 1, (-i,): -1}

    def total(*row):
        assert frozenset(row) in groups
        return add(minus(one), *(opt(i) for i in row))

    def pair(i, j):
        assert any({i, j} <= r for r in groups) and i != j
        return mul(opt(i), opt(j))

    result = [pair(P[zero], B[zero])]
    for i in set(range(3)) - {zero}:
        j = 3 - zero - i
        subtotal = add(
            mul(opt(P[i]), total(*B)),
            minus(mul(opt(P[i]), total(P[j], Q[j], B[j]))),
            pair(P[i], P[j]),
            pair(P[i], Q[j]),
            minus(pair(P[i], B[i])),
        )
        assert subtotal == mul(opt(P[i]), opt(B[zero]))
        result.append(subtotal)
    assert add(*result, minus(mul(opt(B[zero]), total(*P)))) == opt(B[zero])
    return keys[B[zero]]


def forced(C):
    """The input is just the clauses. Neither an arc order nor a query is given."""
    model = RainbowSource(C)
    _, edges = identify(model.triples, parallel=True)
    keys = labels(model)
    groups = {
        frozenset(J) for k in range(3)
        for J in buckets(model.triples, range(len(keys)), k).values()
    }
    by = defaultdict(list)
    for j, (u, v, _) in enumerate(edges):
        by[u, v].append(j)
    absent = set()
    for (u, v), ids in by.items():
        if len(ids) != 2:
            continue
        p, q = [edges[j][2] for j in ids]
        common = set(p) & set(q)
        if len(common) != 1:
            continue
        ends, = common
        for side in (0, 1):
            third, = (R for j, (a, b, R) in enumerate(edges)
                      if (a, b)[side] == (u, v)[side] and j not in ids)
            P, Q, B = (
                [i for z, i in sorted(R.items(), key=lambda t: t[0][side])]
                for R in (p, q, third)
            )
            absent.add(implication(P, Q, B, ends[side], groups, keys))
    return model, absent


def double_edges():
    # External positions are raw colours at their respective ends.
    trits = range(3)
    stats = Counter()
    for p, q in product(permutations(trits), repeat=2):
        R = Counter()
        for i, j in permutations(trits, 2):
            if p[i] != q[j]:
                R[3-i-j, 3-p[i]-q[j]] += 1
        common = {(i, p[i]) for i in trits if p[i] == q[i]}
        if len(common) == 1:
            ((x, y),) = common
            assert R == {(a, b): 1 for a, b in product(trits, repeat=2)
                         if a != x and b != y}
        else:
            assert len(R) == 3
            assert all({r[j] for r in R} == set(trits) for j in (0,1))
            assert set(R.values()) == {1 + int(p == q)}
        stats[len(common)] += 1
    print('coincidences', sorted(stats.items()))


def local():
    """P, Z, X, B, C are link options at two vertices. P transmits
    by +a, Z and X are respectively a departure and an arrival made
    independent by rejoining. B and C use the local colour at their vertex.
    The physical pair has Z+X = k. Free restoration adds X+Z-k.
    """
    I = np.eye(16, dtype=int)
    one = I[-1]
    P, Z, X, B, C = [np.arange(i, i+3) for i in range(0,15,3)]
    z, x, b, c = [I[t[1]]-I[t[2]] for t in (Z,X,B,C)]
    records = Counter()
    for a in range(3):
        sets = [P, Z, X, B, C]
        for j in range(3):
            sets.extend(([P[j], Z[j], B[j]], [P[(j-a)%3], X[j], C[j]]))
        eqs = [sum(I[i] for i in row)-one for row in sets]
        for k in range(3):
            for y, miss in [(b, a-k), (c, -a-k)]:
                options = [('free', [])] + [('sum', [x+z-k*one])]
                for name, var in [('in', x), ('out', z)]:
                    options += [(name, [var-h*one]) for h in range(3)]
                for name, anchor in options:
                    M = reduce_affine(np.array(eqs + [y+x+z-(k+miss)*one] + anchor))
                    assert M is not None
                    cap = Closure(M.shape[1]-1, 2, (
                        (M[i],M[j],0) for row in sets for i,j in combinations(row,2)
                    ))
                    assert 1 in cap.tab
                    records[name, cap.n, tuple(cap.rank)] += 1
    print('two vertices', sorted(records.items()), sum(records.values()))


def isolates(C, model, literal):
    """Alternating third differences over the integers, including the four pad rows."""
    D = force(C, literal)
    keys = labels(model)
    target = keys.index(literal)
    T = model.triples
    owner = {s:T[j][2] for j, core in enumerate(model.source.cores) for s in core.sites}
    rare = set(map(abs, keys))
    pinned = T[target][2]
    dropped = defaultdict(list)
    for i, row in enumerate(D[:len(C)]):
        if all(abs(a) in rare for a in row):
            assert len({owner[abs(a)] for a in row}) == 3
        elif all(abs(a) not in rare for a in row):
            e, = {owner[abs(a)] for a in row}
            if e != pinned:
                dropped[e].append(i)
    assert len(dropped) == model.q-1 and all(len(J)==4 for J in dropped.values())
    removed = set().union(*dropped.values())
    touch = defaultdict(set)
    for i, row in enumerate(D):
        for l in row:
            touch[abs(l)].add(i)
    for e in [None] + list(dropped):
        selected = {j for j, t in enumerate(T) if t[2] not in (pinned,e)} | {target}
        w = model.old_word(selected,pay=False)
        w |= {len(w)+1: 0, len(w)+2: 1}
        assert all(any(w[abs(a)] == (a>0) for a in row)
                   for j, row in enumerate(D) if j not in removed)
        if e is None:
            continue
        for i in dropped[e]:
            # Start each cube at the checked base word.
            vertex = w.copy()
            sites = tuple(map(abs,D[i]))
            assert len(set(sites)) == 3
            sums = Counter()
            affected = set().union(*(touch[s] for s in sites))
            for mask in product(range(2),repeat=3):
                vertex.update(zip(sites,mask))
                for j in affected:
                    if not any(vertex[abs(a)] == (a>0) for a in D[j]):
                        assert j in removed
                        sums[j] += (-1)**sum(mask)
            assert abs(sums[i]) == 1 and all(not t for j,t in sums.items() if j!=i)
    return len(removed)


def measured(seed):
    C, K = build(38,2,seed)
    M, bad = forced(C)
    assert bad == {K[697],K[709]}
    for e in (77,78):
        keys = [K[9*e+3*j+1] for j in range(3)]
        for key in keys:
            if key in bad:
                print(seed,e,key,'isolated',isolates(C,M,key))
            else:
                w = choose(C,key,[])
                assert w and score(C,w)==0 and w[abs(key)] == int(key>0)
                V = w | {len(w)+1:1, len(w)+2:0}
                assert not score(force(C,key),V)
                print(seed,e,key,'verified')
    # Removing the parallel link changes feasibility. The same physical
    # query now has a witness without either of the local blockages.
    A, L = build(38,2,seed,tail=True)
    assert K[697] == L[697] and not forced(A)[1]
    w = choose(A,L[697],[])
    assert w and not score(A,w) and w[abs(L[697])] == int(L[697]>0)
    print(seed,L[697],'other tails verified')


if __name__ == '__main__':
    double_edges()
    local()
    for seed in (37,38):
        measured(seed)
