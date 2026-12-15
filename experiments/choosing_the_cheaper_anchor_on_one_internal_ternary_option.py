"""One old signed literal, no prescribed order, two reversed links.

The small degree comparison uses all options without a boundary relaxation.
The public routine strips an optional balanced component by a two-edge cut.
"""

from functools import lru_cache
from itertools import combinations, permutations
from random import Random

import finding_a_cover_by_one_ternary_equation_per_square as f
import networkx as nx
import numpy as np
from checking_the_ternary_span_and_two_link_transport import ports
from importing_individual_totals_on_a_signed_cubic_colour_pin import requested_index
from one_link_or_two_interior_colours_on_a_single_tour import (
    Closure,
    both,
    get,
    multiple_cubes,
    printed_rows,
    solutions,
    transformed,
)
from quadratic_survival_by_five_blocks_of_ternary_moments import manifest, matrix
from reading_a_ternary_arc_when_two_negative_links_cancel import (
    cross,
    crossed,
    reversals,
)
from reading_a_ternary_arc_when_two_negative_links_cancel import read as exterior
from reading_overlapping_squares_of_a_ternary_transport import frames, partitions
from ternary_cubic_closure_after_the_signed_choice_totals import buckets
from transporting_every_ternary_option_after_crossing_two_links import (
    check,
    convert,
    printed,
)

A = manifest(4)[0]
G, H, INSIDE = 0, 1, 13
BRIDGE = 4


def regimes():
    """Ternary incidences on the same named test in all presentations.
    matrix subtracts 2 on odd indices as a centring offset. An interior
    index uses the raw colour so the constant is reduced by 2 as well.
    """
    T = convert(A, G, H, False)
    w = ((INSIDE, G, H), 1 - 2)
    for name, R in [
        ("free", []),
        ("long", [((G,), 0)]),
        ("short", [((H,), 0)]),
        ("both", [((G, H), 0)]),
    ]:
        yield name, T, matrix(T, [w] + R)
    T = cross(A, G, H)
    yield "old", T, matrix(T, [((INSIDE,), 1 - 2)])


def evaluations(T, N):
    # Separate unisolvent evaluation test on points of total weight <=2.
    m = N.shape[1] - 1
    U = np.eye(m, dtype=int)
    i, j = np.triu_indices(m)
    P = np.vstack([np.zeros(m, dtype=int), U, U[i] + U[j]])
    V = (N[:, :m] @ P.T + N[:, m:]) % 3
    B = (
        np.array(
            [
                V[a] * V[b]
                for k in range(3)
                for row in buckets(T, range(len(T)), k).values()
                for a, b in combinations(row, 2)
            ]
        )
        % 3
    )
    trace = []
    while True:
        # Subtract the affine extrapolation, then the constant.
        H = B.copy()
        H[:, 1:] -= H[:, 0:1]
        H[:, m + 1 :] -= H[:, 1 : m + 1] @ P[m + 1 :].T
        H = H % 3
        rank = high = 0
        for slot in reversed(range(H.shape[1])):
            v = np.flatnonzero(H[rank:, slot])
            if not len(v):
                continue
            p = rank + v[0]
            H[[rank, p]] = H[[p, rank]]
            H[rank] = H[rank, slot] * H[rank] % 3
            H[rank + 1 :] = (H[rank + 1 :] - np.outer(H[rank + 1 :, slot], H[rank])) % 3
            rank += 1
            if slot > m:
                high = rank
            if slot == 0:
                trace.append((rank, rank - high))
                return True, trace
        if trace and rank == trace[-1][0]:
            return False, trace
        trace.append((rank, rank - high))
        low = (H[high:rank, :1] + H[high:rank, 1 : m + 1] @ P.T) % 3
        if rank == high:
            return False, trace
        B = np.vstack([B, (low[:, None, :] * P.T).reshape(-1, len(P))]) % 3


def test_degrees():
    for i, (name, T, N) in enumerate(regimes()):
        cap = Closure(N.shape[1] - 1, 2, both(T, N))
        rejected, trace = evaluations(T, N)
        assert rejected == (1 in cap.tab)
        print("cap", name, cap.summary(), trace)
        assert (1 in cap.tab) == (i >= 2)
        assert cap.n == (153 if i == 0 else 136)
        if i < 2:
            assert len(cap.tab) == (72, 110)[i]
            assert 1 in Closure(N.shape[1] - 1, 3, both(T, N)).tab
    B = crossed(A, G, H)
    all_pairs = list(reversals(ports(B), {i: 1 + int(i in (G, H)) for i in A}))
    assert {(g, h) for g, h, _ in all_pairs} == {(G, H), (5, 6)}


@lru_cache(None)
def base():
    V = np.array(solutions(tuple(A)))
    X, Y = check(A, G, H, INSIDE, (V - V[:, G : G + 1]) % 3)
    assert len(V) == 5 and np.bincount(Y[:, INSIDE], minlength=3).tolist() == [3, 0, 2]
    off = np.zeros(24, dtype=int)
    off[1:8:2] = 2
    return X, Y, (Y + off) % 3


def cellsets(E, D, edge):
    """Only connected sets of four cells touching the requested interior."""
    owner = {e: i for i, (inside, _, _) in enumerate(D) for e in inside}
    if edge not in owner:
        return
    source = {e: i for i, (_, b, _) in enumerate(D) for e in b[2:]}
    neighbors = [set() for i in D]
    for i, (_, p, _) in enumerate(D):
        for e in p[:2]:
            j = source[e]
            neighbors[i].add(j)
            neighbors[j].add(i)
    starts = {frozenset((owner[edge],))}
    for _ in range(3):
        starts = {S | {j} for S in starts for i in S for j in neighbors[i] - S}
    for S in starts:
        V = {u for i in S for e in D[i][0] for u in E[e][:2]}
        if len(V) == 16:
            yield V


def collapse(E, V, J):
    # Given a verified reference assignment, propagate the colour shifts
    # over the complement. The signed sum over its vertices forces the
    # unique affine continuation across the new edge for every assignment.
    retained = {}
    outer = {}
    adj = {}
    first = []
    last = []
    for u, v, M in E:
        if u in V and v in V:
            if (u, v) in retained:
                return
            retained[u, v] = M
            continue
        if u in V:
            first.append(u)
        if v in V:
            last.append(v)
        p = dict(M.keys())
        slope = (p[1] - p[0]) % 3
        adj.setdefault(u, []).append((v, slope))
        adj.setdefault(v, []).append((u, slope))
        ((x, y),) = [(x, y) for (x, y), i in M.items() if i in J]
        outer[u, v] = x, y, M
    if not outer:
        return retained
    if (
        len(first) != 1
        or len(last) != 1
        or len(outer) != sum(u not in V or v not in V for u, v, _ in E)
    ):
        return
    u, v = first[0], last[0]
    if (u, v) in retained:
        return
    step = {u: 1}
    todo = [u]
    for i in todo:
        for j, k in adj[i]:
            t = step[i] * k % 3
            if j in step and step[j] != t:
                return
            if j not in step:
                step[j] = t
                todo.append(j)
    if len(step) != len(adj):
        return
    alias = {}
    for t in range(3):
        chosen = []
        for (a, b), (x, y, M) in outer.items():
            i, j = (x + step[a] * t) % 3, (y + step[b] * t) % 3
            if a == u:
                left = i
            if b == v:
                right = j
            chosen.append(M[i, j])
        alias[left, right] = tuple(chosen)
    retained[u, v] = alias
    return retained


@lru_cache(None)
def pattern():
    E = {}
    for i, (x, y, e) in enumerate(cross(A, G, H)):
        E.setdefault((x // 3, 8 + y // 3), {})[x % 3, y % 3] = i
    return E


def oriented(E, u, v):
    return E[u, v] if (u, v) in E else {(y, x): j for (x, y), j in E[v, u].items()}


def align(E, req):
    target = pattern()
    G = nx.Graph(list(target))
    F = nx.Graph(list(E))
    if len(E) != 24:
        return
    for iso in nx.algorithms.isomorphism.GraphMatcher(G, F).isomorphisms_iter():
        for perm in permutations(range(3)):
            # Once fixed at one vertex the permutations are forced.
            sig = {0: perm}
            for u, v in nx.bfs_edges(G, 0):
                p = oriented(target, u, v)
                q = dict(oriented(E, iso[u], iso[v]).keys())
                res = [0] * 3
                for x, y in p:
                    res[y] = q[sig[u][x]]
                sig[v] = tuple(res)
            image = {}
            for (u, v), M in target.items():
                R = oriented(E, iso[u], iso[v])
                for (x, y), j in M.items():
                    t = R.get((sig[u][x], sig[v][y]))
                    if t is not None:
                        image[j] = t if isinstance(t, tuple) else (t,)
            if len(image) == 72:
                for c in range(3):
                    if image[3 * INSIDE + c] == (req,):
                        yield image, c


def read(C, literal, log=None):
    if log is None:
        log = []
    try:
        M = f.RainbowSource(C)
        req = requested_index(M, literal)
    except (ValueError, StopIteration):
        return
    P = f.identify(M.triples, parallel=True)
    if not P:
        return
    sides, E = P
    (e,) = [i for i, (_, _, m) in enumerate(E) if req in m.values()]
    for S in partitions(sides, E):
        count, D = frames(E, S)
        if not count:
            continue
        rows = list(f.port_rows(E, D))
        cons, lines = f.equations(rows)
        z = f.solution(cons + lines)
        if z is None:
            continue
        J = f.lift(E, D, rows, z)
        for V in cellsets(E, D, e):
            R = collapse(E, V, J)
            if R is None:
                continue
            for image, c in align(R, req):
                log.append((len(D), len(V), c))
                if c == 1:
                    _, T, N = list(regimes())[-1]
                    assert 1 in Closure(N.shape[1] - 1, 2, both(T, N)).tab
                    return False
                for Y in base()[2]:
                    if Y[INSIDE] != c:
                        continue
                    covered = {j for i, v in enumerate(Y) for j in image[3 * i + v]}
                    assert len(covered) == len(E) and req in covered
                    W = M.old_word(covered, pay=False)
                    assert W and W[abs(literal)] == int(literal > 0)
                    assert all(any(W[abs(t)] == int(t > 0) for t in row) for row in C)
                    return W
    return None


def cut(w):
    if w == 0:
        return A[:]
    assert w >= 3
    # A w by w torus with steps to the right and down.
    tail = len(A)
    out = A[:]
    for i in range(w):
        for j in range(w):
            out.extend(
                [
                    tail + 2 * (i * w + (j - 1) % w),
                    tail + 2 * (((i - 1) % w) * w + j) + 1,
                ]
            )
    x, y = out.index(BRIDGE), out.index(tail)
    out[x], out[y] = out[y], out[x]
    return out


def run(w, seed):
    U = cut(w)
    T = cross(U, G, H)
    C, K = transformed(printed_rows(len(T) // 3, T), Random(seed))
    edge = len(U) + INSIDE - len(A)
    labels = []
    log = []
    for c in range(3):
        u = K[9 * edge + 3 * c + 1]
        labels.append(u)
        W = read(C, u, log)
        assert (W is False) if c == 1 else bool(W)
    if w == 0:
        assert labels == [[-184, 32, -81], [-177, 1, 70]][seed - 37]
        assert exterior(C, labels[1]) is None
        _, _, M, _, _, _, _, _, N = get(T, 3 * edge + 1, seed)
        assert 1 in Closure(N.shape[1] - 1, 2, both(M.triples, N)).tab
        assert multiple_cubes(C, M, [labels[1]]) == 4 * 23
    print("signed", w, seed, len(C), labels, log, flush=True)


if __name__ == "__main__":
    assert __debug__
    X, Y, _ = base()
    printed(A, G, H, X, Y)
    test_degrees()
    for w in (0, 3, 4, 7, 11):
        for seed in (37, 38):
            run(w, seed)
