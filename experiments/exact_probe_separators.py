"""Recover the paths, sum exact separator tables, and independently contract a row chain."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod


def build_physical(n, rows, length, copies):
    apex, probe = n, n+1
    adj = [[] for _ in range(n+2)]

    def link(a, b):
        adj[a].append(b)
        adj[b].append(a)

    def path(a, b):
        last = a
        for _ in range(length-1):
            new = len(adj)
            adj.append([])
            link(last, new)
            last = new
        link(last, b)

    for row in rows:
        for a, b in combinations((apex, *row), 2):
            for _ in range(copies):
                path(a, b)
    path(apex, 0)
    link(apex, probe)
    link(probe, 0)
    return adj, apex, probe


def chain_tables(adj, query):
    terminals = {v for v, hood in enumerate(adj) if len(hood) != 2} | set(query)
    lengths = defaultdict(Counter)
    for start in terminals:
        for first in adj[start]:
            prev, v, size = start, first, 1
            while v not in terminals:
                a, b = adj[v]
                prev, v = v, (b if prev == a else a)
                size += 1
            if start < v or (start == v and first < prev):
                lengths[start, v][size] += 1
    # None of the connected test graphs has a terminal-free cycle.
    assert sum(sum(l*k for l, k in counts.items()) for counts in lengths.values()) == sum(map(len, adj))//2
    edges = {}
    for pair, copies in lengths.items():
        eq = prod(((3**l+(-1)**l)//2)**k for l, k in copies.items())
        neq = prod(((3**l-(-1)**l)//2)**k for l, k in copies.items())
        edges[pair] = (eq, neq)
    return terminals, edges


def components(nodes, neighbors):
    todo = set(nodes)
    groups = []
    while todo:
        seed = todo.pop()
        block = [seed]
        for v in block:
            fresh = neighbors[v] & todo
            todo.difference_update(fresh)
            block.extend(fresh)
        groups.append(frozenset(block))
    return groups


def separator_plan(nodes, neighbors):
    if len(nodes) <= 4:
        return tuple(nodes), []
    candidates = [()] + [(x,) for x in nodes] + list(combinations(nodes, 2))
    for separator in candidates:
        blocks = components(nodes-set(separator), neighbors)
        if max((len(b) for b in blocks), default=0)*3 <= 2*len(nodes):
            return separator, [(b, separator_plan(b, neighbors)) for b in blocks]
    raise AssertionError("these particular test graphs have balanced separators of size at most two")


def exact_separator_counts(adj, apex, probe):
    terminals, edges = chain_tables(adj, (apex, probe))
    # The test source names its apex. The proof permits trying all planarizing vertices.
    nodes = terminals-{apex}
    neighbors = {v: set() for v in nodes}
    unary = {v: (1, 1) for v in nodes}
    for (i, j), weights in edges.items():
        if apex in (i,j):
            unary[j if i == apex else i] = weights
        else:
            neighbors[i].add(j)
            neighbors[j].add(i)
    plan = separator_plan(nodes, neighbors)

    def partition(recipe, fields):
        s, children = recipe
        inside = [(i,j,edges[tuple(sorted((i,j)))]) for i,j in combinations(s,2) if j in neighbors[i]]
        total = 0
        for word in product(range(2), repeat=len(s)):
            labels = dict(zip(s,word))
            ways = prod(fields[i][labels[i]] for i in s)
            if not ways:
                continue
            ways *= prod(pair[labels[i]^labels[j]] for i,j,pair in inside)
            for child, subplan in children:
                next_fields = {v: list(fields[v]) for v in child}
                for i in s:
                    for j in neighbors[i] & child:
                        pair = edges[tuple(sorted((i,j)))]
                        for bit in (0,1):
                            next_fields[j][bit] *= pair[labels[i]^bit]
                ways *= partition(subplan, next_fields)
            total += ways
        return total

    out = []
    for bit in (0, 1):
        fields = unary.copy()
        fields[probe] = tuple(x if i == bit else 0 for i,x in enumerate(fields[probe]))
        out.append(partition(plan, fields))
    return out


def direct_physical(adj, apex, probe):
    """Gray-order physical sum with the apex fixed; no path transfers used."""
    sites = [v for v in range(len(adj)) if v != apex]
    colors = [0]*len(adj)
    cut, counts = 0, [1, 0]
    for step in range(1, 1 << len(sites)):
        v = sites[(step & -step).bit_length()-1]
        cut += len(adj[v])-2*sum(colors[v] != colors[w] for w in adj[v])
        colors[v] ^= 1
        counts[colors[probe]] += 1 << cut
    return counts


def row_chain_weights(row_weight):
    """Sum six equality blocks and their private zero pin in the original clause variables."""
    transfer = [[sum(row_weight[x+p+q]*row_weight[y+p+q]
                     for p,q in product((0,1),repeat=2)) for y in (0,1)] for x in (0,1)]
    end = [1, 1]
    for _ in range(6):
        end = [sum(transfer[x][y]*end[y] for y in (0,1)) for x in (0,1)]
    answer = [0, 0]
    for t,x,z,p,w,b in product((0,1),repeat=6):
        answer[t] += end[x]*prod(row_weight[k] for k in (t+x+z, p+z+w, p+w+b, p+b+z))
    return answer


def physical_control():
    # The guard site has index zero; its Boolean value one means equality to the apex.
    # Signal x_i=1+i, private pair (8+2i,9+2i), zero pin z=20,p=21,w=22,b=23.
    rows = [row for i in range(6) for row in ((1+i,8+2*i,9+2*i),(2+i,8+2*i,9+2*i))]
    rows += [(0,1,20),(21,20,22),(21,22,23),(21,23,20)]
    n = 24
    assert max(Counter(v for row in rows for v in row).values()) <= 3
    assert row_chain_weights([0, 1, 0, 0]) == [1, 64]
    length = 3
    while 3**length < n+2:
        length += 2
    copies = (n+8)*3**length
    adj, apex, probe = build_physical(n, rows, length, copies)
    separator = exact_separator_counts(adj, apex, probe)
    a, b = (3**length-1)//2, (3**length+1)//2
    eq, neq = a**copies, b**copies
    weights = [eq**(6-(1+k)*(3-k))*neq**((1+k)*(3-k)) for k in range(4)]
    guard0, guard1 = row_chain_weights(weights)
    # With t different the probe options both have weight two and the path contributes b.
    # With t equal they have weights one and four and the path contributes a.
    independent = [2*b*guard0+a*guard1, 2*b*guard0+4*a*guard1]
    assert independent == separator
    n_edges = sum(map(len,adj))//2
    assert n_edges == 6*len(rows)*copies*length+length+2
    return len(adj), n_edges, sum(separator).bit_length(), 10**10*separator[0]//sum(separator)


if __name__ == '__main__':
    adj, apex, probe = build_physical(3, [(0,1,2)], 3, 1)
    direct = direct_physical(adj, apex, probe)
    assert direct == exact_separator_counts(adj, apex, probe)
    print('small directly summed physical colorings / pinned probe counts', 2**(len(adj)-1), direct)
    print('structured vertices, physical edges, partition bits, floor(10^10 P(probe=apex))', physical_control())
