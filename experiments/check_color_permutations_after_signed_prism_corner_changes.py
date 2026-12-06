"""Change one to three real binary-with-pad corner packets in the signed prism."""

from collections import Counter
from itertools import combinations, product

import networkx as nx

from check_signed_compensation_of_a_recovered_flow_rotation import characters
from check_unmarked_cubic_flows_on_numbered_sat import ForkFormula, read_domains, scrambled_edges
from local_linear_actions_on_binary_plane_configurations import fit
from reading_cubic_flows_without_marked_vertex_planes import unmarked_flow_solution


def run():
    n, original, _, _, _ = scrambled_edges(nx.circular_ladder_graph(3), 7)
    names, fixed, equations, holes = read_domains(ForkFormula(tuple(range(1,n+1)),original))
    planes = [tuple(sorted(h)) for h in holes]
    physical = []
    for char in characters(planes):
        constraints = [(p[j], (v >> j)&1) for p,v in zip(planes,char,strict=True) for j in (0,1)]
        z = fit([*equations,*constraints])
        physical.append({v: fixed.get(abs(i), (z >> abs(i)) & 1) ^ (i < 0) for v,i in names.items()})
    def loss(rows, word):
        return sum(not any(word[abs(lit)] == (lit > 0) for lit in row) for row in rows)
    orbit = [w for w in physical if loss(original,w) == 0]
    assert len(orbit) == 6
    pad = 19
    packets = {}
    for j,row in enumerate(original):
        if abs(row[-1]) == pad:
            packets.setdefault(row[:2],[]).append(j)
    groups = list(packets)
    assert len(groups) == 9 and all(len(ids) == 2 for ids in packets.values())
    for ls, ids in packets.items():
        assert original[ids[0]][-1] == -original[ids[1]][-1]

    def port(w, pair):
        return sum(int(w[abs(l)] == (l > 0)) << j for j,l in enumerate(pair))
    colors = [[port(w,ls) for ls in groups] for w in orbit]
    assert all(sorted(row[j] for row in colors) == [1,1,2,2,3,3] for j in range(9))
    def edited(changes):
        rows = list(original)
        for e,t in changes:
            a,b = groups[e]
            for j in packets[a,b]:
                rows[j] = (-a if t & 1 else a, -b if t & 2 else b, rows[j][-1])
        return rows

    histogram = Counter()
    witness = None
    for k in (1,2,3):
        for sites in combinations(range(9),k):
            for values in product((1,2,3),repeat=k):
                changes = list(zip(sites,values,strict=True))
                scores = [sum(color[e] == t for e,t in changes) for color in colors]
                assert sum(scores) == 2*k and min(scores) <= k//3
                histogram[k,min(scores)] += 1
                if k == 1 or (min(scores) and witness is None):
                    rows = edited(changes)
                    assert scores == [loss(rows,w) for w in orbit]
                    if min(scores):
                        good = [w for w in physical if loss(rows,w) == 0]
                        if good:
                            witness = changes, good[0], len(good)
    assert witness is not None
    assert histogram == {(1,0):27, (2,0):324, (3,0):2169, (3,1):99}
    changes,word,count = witness
    rows = edited(changes)
    newdata = read_domains(ForkFormula(tuple(range(1,n+1)),rows))
    try:
        unmarked_flow_solution(*newdata[2:])
    except ValueError as exc:
        assert "no common signed origin" in str(exc)
    else:
        raise AssertionError("inconsistent marks unexpectedly had a common origin")
    assert loss(rows, word) == 0
    bits = sum(value << (v-1) for v,value in word.items())
    assert changes == [(0,1),(1,2),(2,3)] and count == 22 and bits == 0x627b9661
    print("signed single/double/triple corner changes by optimum on six words", sorted(histogram.items()))
    print("three edited packets (from zero), unrecovered legal character, count", changes, hex(bits), count)


if __name__ == "__main__":
    run()
