"""The connected-remainder case of the reverse reduction. All edges indexed."""

from itertools import permutations, combinations
from random import Random

import networkx as nx

from check_unconditioned_three_occurrence_native_sources import transformed
from checking_signed_linkages_against_the_whole_factor import tiny
from closing_two_paths_by_extending_prescribed_colours import read
from rainbow_matchings_in_the_compact_sat_source import printed_rows


def cross(edges, ids):
    """The caller supplies three distinct occurrences, intended for 0,1,2."""
    h, f, g = ids
    n = len(edges) // 3
    assert len(set(ids)) == 3
    X, Y = map(sorted, zip(*edges))
    L = {x: i for i, x in enumerate(sorted(set(X)))}
    R = {y: i for i, y in enumerate(sorted(set(Y)))}
    assert len(L) == len(R) == n and not L.keys() & R.keys()
    H = nx.Graph()
    H.add_nodes_from(X + Y)
    H.add_edges_from(e for i, e in enumerate(edges) if i not in ids)
    if not nx.is_connected(H):
        raise ValueError("disconnected remainder")
    B = list(edges)
    B[f], B[g] = (B[f][0], B[g][1]), (B[g][0], B[f][1])
    P = {f: (1, 2, 0), g: (2, 0, 1), h: (0, 2, 1)}
    return [
        (3 * L[u] + x, 3 * R[v] + y, e)
        for e, (u, v) in enumerate(B)
        for x, y in enumerate(P.get(e, (0, 1, 2)))
    ]


def compare(edges, ids, seed):
    T = cross(edges, ids)
    q = len(edges)
    R, K = transformed(printed_rows(q, T), Random(seed))
    W = read(R, K[9 * ids[1] + 4], backend=tiny)
    ref = tiny(edges, ids)
    assert W is not None and bool(W) == bool(ref)
    if W:
        ans = []
        for e in range(q):
            (idx,) = [
                c
                for c in range(3)
                if W[abs(K[9 * e + 1 + 3 * c])] == int(K[9 * e + 1 + 3 * c] > 0)
            ]
            ans.append(idx)
        assert [ans[i] for i in ids] == [0, 1, 2]
        for u in {v for p in edges for v in p}:
            assert {ans[i] for i, p in enumerate(edges) if u in p} == {0, 1, 2}
    return bool(W), len({(x // 3, y // 3) for x, y, _ in T}) < q


if __name__ == "__main__":
    base = [(i, 5 + (i + t) % 5) for i in range(5) for t in range(3)]
    tally = [0] * 4
    for k, ids in enumerate(combinations(range(15), 3)):
        if len(set(x for i in ids for x in base[i])) != 6:
            continue
        for order in permutations(ids):
            ok, dup = compare(base, order, 37 + k % 2)
            tally[ok * 2 + dup] += 1
    # Double edges and adjacent prescriptions.
    parallel = [(0, 3), (0, 3), (0, 4), (1, 4), (1, 4), (1, 5), (2, 5), (2, 5), (2, 3)]
    for k, ids in enumerate(combinations(range(9), 3)):
        try:
            cross(parallel, ids)
        except ValueError:
            continue
        ok, dup = compare(parallel, ids, 37 + k % 2)
        tally[ok * 2 + dup] += 1
    print("negative then positive, simple then parallel", tally, sum(tally))
