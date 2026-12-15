"""Two terminal pairs, a perfect matching of zero pins and the late third colour."""
from collections import Counter, defaultdict
from itertools import product
from random import Random

import networkx as nx

from check_unconditioned_three_occurrence_native_sources import transformed
from rainbow_matchings_in_the_compact_sat_source import printed_rows
from switches_for_a_late_third_colour_in_the_signed_clauses import (
    WHEEL, Network, two_colours, two_returns,
)


def switch_graph(n, arcs):
    # Demands 0 to 2 and 1 to 3. Test each avoiding both other terminals.
    # Shortcuts to sources and from sinks preserve the joint decision.
    D = set(arcs)
    assert n >= 4 and all(0 <= i < n and 0 <= j < n and i != j for i, j in D)
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    G.add_edges_from(D)
    if any(not nx.has_path(G.subgraph(set(G)-{1-v, 3-v}), v, v+2) for v in (0,1)):
        return switch_graph(6, bowtie(False))
    D.update((i, j) for i in range(n) for j in range(n)
             if i != j and (i in (2, 3) or j in (0, 1)))
    marks = [(2, 0), (3, 1)]
    ordered = marks + sorted(D-set(marks))
    E, head, tail = [], {}, {}
    holes_out, holes_in = [], []
    for v in range(n):
        a = [j for j, (u, w) in enumerate(ordered) if w == v]
        b = [j for j, (u, w) in enumerate(ordered) if u == v]
        assert min(len(a), len(b)) >= 2
        # Binary comb towards the bottleneck, then reversed comb out.
        left = len(holes_out)+len(holes_in)
        right = left+len(a)-1
        holes_out.extend(range(left, right))
        holes_in.extend(range(right, right+len(b)-1))
        head.update((e, left+max(0, i-1)) for i, e in enumerate(a))
        tail.update((e, right+max(0, i-1)) for i, e in enumerate(b))
        E.extend((v, v+1) for v in range(left, right-1))
        E.extend((v+1, v) for v in range(right, right+len(b)-2))
        E.append((right-1, right+len(b)-2))
    E = [(tail[e], head[e]) for e in range(len(ordered))] + E
    zero = len(E)
    # Match ports avoiding any existing adjacency. Each side forbids at
    # most three per vertex and has size at least six.
    H = nx.Graph(E)
    assert len(holes_in) == len(holes_out) >= 6
    M = nx.Graph()
    M.add_nodes_from(H)
    M.add_edges_from((x,y) for x in holes_out for y in holes_in if y not in H[x])
    matching = nx.algorithms.bipartite.maximum_matching(M, top_nodes=holes_out)
    E += [(x, matching[x]) for x in holes_out]
    assert len(nx.Graph(E).edges) == len(E)
    assert sorted(i for e in E[zero:] for i in e) == list(range(len(E)//2))
    assert all(u != v for u, v in E)
    assert all(Counter(e[j] for e in E) == Counter({v: 2 for v in range(len(E)//2)})
               for j in range(2))
    return E, zero


def physical(E):
    # Put the inter-wheel arcs first in the same order as E.
    m = len(E)//2
    left, right = defaultdict(list), defaultdict(list)
    for j, (u, v) in enumerate(E):
        left[u].append(j)
        right[v].append(j)
    ports = [None] * len(E)
    for v in range(m):
        send = dict(zip(left[v], WHEEL[10:]))
        assert len(right[v]) == 2
        for e in left[v]:
            ports[e] = (10*v+send[e], None)
        for j, i in enumerate(WHEEL[:10]):
            if i < 10:
                ports.append((10*v+i, 10*v+j))

    for v in range(m):
        for i, e in enumerate(right[v]):
            ports[e] = (ports[e][0], 10*v+WHEEL.index(10+i))
    T = []
    def emit(u, v, shift):
        e = len(T)//3
        T.extend((3*u+i, 3*v+(i+shift)%3, e) for i in range(3))
    for i, j in ports:
        emit(i, j, j%2-2*(i%2))
    for v in range(5*m):
        for i, j in product(range(2), repeat=2):
            emit(2*v+i, 2*v+j, int(i == j == 0))
    return T, [x for x, _ in ports[:len(E)]]


def instance(n, arcs, seed):
    E, zero = switch_graph(n, arcs)
    T, tail = physical(E)
    C, K = transformed(printed_rows(len(T)//3, T), Random(seed))
    def pin(j, x):
        return K[9*j+3*((x+2*(tail[j]%2))%3)+1]
    return C, [pin(j, 0) for j in range(zero, len(E))], pin(0, 1), pin(1, 2)


def bowtie(hit, n=6):
    # The extra path for 0 is useful only on YES.
    A = [(0, 4), (1, 4), (4, 2), (4, 3), (0, 5), (n-1, 2 if hit else 4)]
    A += [(u, u+1) for u in range(5, n-1)]
    return A


def check(n, arcs, seed, hit, report=True):
    C, zeros, a, b = instance(n, arcs, seed)
    model = Network(C)
    assert len(model.edges)*225 == len(C)
    assert len(set(abs(x) for x in [*zeros, a, b])) == len(zeros)+2
    # Every missing colour gives a full word, including the first prefix.
    for pins in (zeros+[a], zeros+[b], [a, b]):
        assert model.solve(pins)
    allpins = zeros+[a, b]
    assert model.solve(allpins) is None
    # Naming the last wire in the background colour always works here.
    e, _ = model.lookup[model.rare[b]]
    zz = model.lookup[model.rare[zeros[0]]][1]
    back = next(l for l, i in model.rare.items() if model.lookup.get(i) == (e, zz))
    if len(C) <= 68400:
        assert model.solve(zeros+[a, back])
    notes = []
    W = model.solve(allpins, notes, budget=100000)
    assert bool(W) == hit and W is not None
    if report:
        print(n, seed, hit, len(C), len(zeros), a, b, back, notes, flush=True)


def cross(k):
    # Every left-right path meets every top-bottom path. One half of each
    # of the two outer rows and columns gives a feasible fractional routing.
    def v(i, j):
        return 4+k*i+j
    A = []
    for i in range(k):
        for j in range(k):
            if i < k-1:
                A.append((v(i,j),v(i+1,j)))
            if j < k-1:
                A.append((v(i,j),v(i,j+1)))
    for i in (0,k-1):
        A.extend([(0,v(i,0)), (v(i,k-1),2), (1,v(0,i)), (v(k-1,i),3)])
    routes = [[0]+[v(i,j) for j in range(k)]+[2] for i in (0,k-1)]
    routes += [[1]+[v(i,j) for i in range(k)]+[3] for j in (0,k-1)]
    assert all((x,y) in A for row in routes for x,y in zip(row,row[1:]))
    assert max(Counter(v for row in routes for v in row).values()) == 2
    wrong = [[0, v(k-1,0), 3], [1]+[v(i,k-1) for i in range(k)]+[2]]
    assert all((x,y) in A for row in wrong for x,y in zip(row,row[1:]))
    assert set(wrong[0]).isdisjoint(wrong[1])
    return A


def small():
    # Compare to directed paths on the input, retaining the labels.
    out = Counter()
    possible = [(x,y) for x in (0,1,4) for y in (2,3,4) if x != y]
    for mask in range(1<<len(possible)):
        arcs = [e for j,e in enumerate(possible) if mask>>j&1]
        G = nx.DiGraph()
        G.add_nodes_from(range(5))
        G.add_edges_from(arcs)
        paths = [list(nx.all_simple_paths(G, v, v+2)) for v in (0,1)]
        if not all(paths):
            continue
        hit = any(set(p).isdisjoint(q) for p,q in product(*paths))
        E, zero = switch_graph(5, arcs)
        assert nx.edge_connectivity(nx.Graph(E[:zero])) >= 3
        assert nx.edge_connectivity(nx.Graph(E)) == 4
        H = dict(enumerate(E))
        P = dict.fromkeys(range(zero, len(E)), 0)
        for pins in (P|{0:1}, P|{1:2}, {0:1, 1:2}):
            W = two_colours(H, pins)
            assert W and pins.items() <= W.items()
            balance = Counter()
            for e,(u,v) in H.items():
                balance[u,W[e]] += 1
                balance[v,W[e]] -= 1
            assert not any(balance.values())
        W = two_returns(H, P|{0:1, 1:2}, 100000, [])
        assert W is not None and bool(W) == hit
        out[hit] += 1
    print("independent", out)
    # Two-colour impossible trial on a doubled directed pair.
    assert two_colours({0:(0,1), 1:(0,1), 2:(1,0), 3:(1,0)}, {0:0,1:0,2:1}) is False


if __name__ == "__main__":
    small()
    for seed in (37,38):
        for k in (2,4):
            check(4+k*k, cross(k), seed, False)
    for n, hit, seed in product((6, 21), (False, True), (37, 38)):
        check(n, bowtie(hit, n), seed, hit)
