"""Finite support, cut, and Schur certificates for the long framed route family."""

from itertools import combinations
from balanced_three_readouts import bits, make_graph
from framed_schur_targets import schur_targets


def build(q, length, exceptions, r, broken=False):
    paths = []
    next_site = 3  # a,b,t
    path_edges = [(0,1)]
    special = {}
    for j in range(q):
        path = [0] + list(range(next_site,next_site+length-1)) + [1]
        next_site += length-1
        paths.append(path)
        for x in range(length//2,length//2+exceptions):
            special[path[x]] = len(special)
        for x in range(length):
            if not (broken and x == 2):
                path_edges.append((path[x],path[x+1]))
    assert len(special) < r
    rsites = list(range(next_site,next_site+r))
    edge_list = path_edges + [(rsites[x],rsites[(x+1)%r]) for x in range(r)]
    for v in range(next_site):
        for j,w in enumerate(rsites):
            if special.get(v) != j:
                edge_list.append((v,w))
    return make_graph(next_site+r,edge_list), paths, rsites


def cutrank(graph, left, right, stop):
    pivots = {}
    for v in bits(left):
        row = graph[v] & right
        while row:
            p = row.bit_length()
            if p in pivots:
                row ^= pivots[p]
            else:
                pivots[p] = row
                break
        if len(pivots) == stop:
            break
    return len(pivots)


def prime(graph):
    full = (1 << len(graph))-1
    for left in range(1, (full+1)//2):
        right = full ^ left
        if min(left.bit_count(), right.bit_count()) >= 2 and cutrank(graph,left,right,2) < 2:
            return False
    return True


def witnesses(graph):
    best = None
    common = (1 << len(graph)) - 1
    for s in range(7,1 << len(graph),8):
        if all(not ((graph[v] & s).bit_count() % 2) for v in bits(s)):
            common &= s
            size = s.bit_count()-3
            if best is None or best > size:
                best = size
    return best, common


def induced(graph, sites):
    return make_graph(len(sites), [(i,j) for i,j in combinations(range(len(sites)),2)
                                  if (graph[sites[i]] >> sites[j]) & 1])


def low_budget(graph):
    outcomes = set()
    for h1,h2 in combinations(range(3,len(graph)),2):
        outcomes |= set(schur_targets(induced(graph,[0,1,2,h1,h2])))
    return outcomes


def terminal_link(graph, rs, deletion):
    full = (1 << len(graph))-1
    rmask = sum(1 << r for r in rs)
    normal = full & ~rmask & ~7 & ~deletion
    left_fill = normal
    while True:
        left = left_fill | 7
        if cutrank(graph,left,full & ~left & ~deletion,3) < 3:
            return False
        if left_fill == 0:
            return True
        left_fill = (left_fill-1) & normal


def matching_path(graph, path):
    sites = [0,1,2] + path[1:-1]
    return 0 in schur_targets(induced(graph,sites))


def check_framed_cuts():
    # Directly test all cuts on all eight labelled target cores and one
    # helper with each of the eight possible terminal footprints.
    cases = 0
    for core in range(8):
        for tag in range(8):
            pairs = list(combinations(range(3),2))
            edges = [(i,i+4) for i in range(3)]
            edges += [pair for j,pair in enumerate(pairs) if core >> j & 1]
            edges += [(i,3) for i in range(3) if tag >> i & 1]
            graph = make_graph(7,edges)
            for left in range(128):
                right = 127 ^ left
                split = sum(((left>>i) ^ (left>>(i+4))) & 1 for i in range(3))
                assert cutrank(graph,left,right,3) >= split
                cases += 1
    return cases


def main():
    count = 0
    robust = 0
    prime_checks = 0
    for q, length, h, r in ((1,7,1,5),(1,7,2,5),(1,8,2,6),(2,7,2,6)):
        for broken in (False,True):
            graph, paths, helpers = build(q,length,h,r,broken)
            assert low_budget(graph) == set(range(1,7))
            best, common = witnesses(graph)
            if broken:
                assert best is None
            else:
                assert best is not None and length//2 <= best <= length-1
                if q == 1 and h == 1:
                    assert best == length-1 and all((common >> i) & 1 for i in paths[0])
                assert all(matching_path(graph,p) for p in paths)
                if h >= 2:
                    for size in range(q):
                        for deleted in combinations(range(3,len(graph)),size):
                            mask = sum(1 << j for j in deleted)
                            assert terminal_link(graph,helpers,mask)
                            assert any(not set(deleted).intersection(p) for p in paths)
                            robust += 1
            if len(graph) <= 17:
                assert prime(graph)
                prime_checks += 1
            count += 1
    print(count, "direct complete positive-pin searches and exact two-helper labelled lists;")
    print(prime_checks, "exhaustive split-primality checks,", robust, "full terminal-linkage deletion cases;")
    print(check_framed_cuts(),"complete cut-rank comparisons on small framed instances")


if __name__ == '__main__':
    main()
