"""Direct target/orbit comparisons and finite framed logical-port tests."""

from collections import deque
from itertools import combinations, product
from random import Random

from balanced_three_readouts import bits, lc, make_graph, xor
from balanced_three_solver import normal_witness


def inverse_rhs(a, rhs):
    n = len(a)
    rows = [x | (y << n) for x,y in zip(a,rhs)]
    for i in range(n):
        j = next((j for j in range(i,n) if (rows[j] >> i) & 1), None)
        if j is None:
            return None
        rows[i], rows[j] = rows[j], rows[i]
        for j in range(n):
            if j != i and rows[j] >> i & 1:
                rows[j] ^= rows[i]
    return [x >> n for x in rows]


def core_edges(rows, k):
    return sum(((rows[i] >> j) & 1) << t for t,(i,j) in enumerate(combinations(range(k),2)))


def schur_targets(g, k=3, diagonals=True):
    answer = {}
    for state in product(range(3 if diagonals else 2), repeat=len(g)-k):
        inside = [k+i for i,x in enumerate(state) if x]
        a = [sum(((g[i] >> j) & 1) << h for h,j in enumerate(inside)) for i in inside]
        for h,i in enumerate(inside):
            if state[i-k] == 2:
                a[h] ^= 1 << h
        y = inverse_rhs(a,[g[j] & ((1 << k)-1) for j in inside])
        if y is None:
            continue
        out = [g[i] ^ xor(y[h] for h,j in enumerate(inside) if g[i] >> j & 1)
               for i in range(k)]
        answer.setdefault(core_edges(out,k), state)
    return answer


def framed_orbit(g, k, pivot):
    n = len(g)
    initial = tuple(row | ((1 << (n+i)) if i<k else 0) for i,row in enumerate(g))
    initial += tuple(1 << i for i in range(k))
    retained = ((1 << k)-1) | (((1 << k)-1) << n)
    queue, seen = deque([initial]), {initial}
    answer = set()
    while queue:
        graph = queue.popleft()
        if all(graph[n+i] & retained == 1 << i for i in range(k)):
            answer.add(core_edges(graph,k))
        if pivot:
            moves = (lc(lc(lc(graph,i),j),i) for i,j in combinations(range(n+k),2) if graph[i] >> j & 1)
        else:
            moves = (lc(graph,i) for i in range(n+k) if graph[i].bit_count() > 1)
        for h in moves:
            if h not in seen:
                seen.add(h)
                queue.append(h)
    return answer, len(seen)


def rooted_colors(g, terminals, dim, fixed_zero=False):
    for tail in product(range(1 << dim), repeat=len(g)-len(terminals)):
        s = tuple(terminals) + tail
        y = [xor(s[j] for j in bits(row)) for row in g]
        if fixed_zero and any(y[:len(terminals)]):
            continue
        if all(not a or b in (0,a) for a,b in zip(s,y)):
            return tail
    return None


def logical_witness(helpers, p, q, h, diagonal):
    m = len(helpers)
    g = tuple(row | (((p >> i) & 1) << m) | (((q >> i) & 1) << (m+1))
              for i,row in enumerate(helpers)) + (p | (h << (m+1)), q | (h << m))
    z = [((int(i==m)) + 2*(((g[m] >> i) & 1) ^ ((1 ^ diagonal)*int(i==m))) + 4*int(i==m+1))
         for i in range(m+2)]
    s = normal_witness(g,z)
    if s is not None:
        assert s[m] and s[m+1] and s[m] != s[m+1]
        assert xor(s[j] for j in bits(g[m])) == (s[m] if diagonal else 0)
    return s


def main():
    rng = Random(219343)
    count, orbits, pivots, logical = 0, 0, 0, 0
    for n,k in ((3,3),(4,3),(5,3),(5,2),(6,2)):
        e = list(combinations(range(n),2))
        cases = range(1 << len(e)) if n <= 4 else rng.sample(range(1 << len(e)),15)
        for m in cases:
            g = make_graph(n,[x for j,x in enumerate(e) if m >> j & 1])
            for only_pivot in (False,True):
                answer, size = framed_orbit(g,k,only_pivot)
                assert answer == set(schur_targets(g,k,not only_pivot))
                if only_pivot:
                    pivots += size
                else:
                    orbits += size
            count += 1
    for m in range(2,8):
        for _ in range(28):
            helpers = make_graph(m,[e for e in combinations(range(m),2) if rng.randrange(2)])
            p,q = rng.sample(range(1,1 << m),2)
            # Physical terminal rows p,p,q make the first diagonal visible.
            edges = [(i,j) for i,j in combinations(range(m),2) if helpers[i] >> j & 1]
            physical = make_graph(m+3, [(i+3,j+3) for i,j in edges] +
                                  [(i,j+3) for i,row in enumerate((p,p,q)) for j in bits(row)])
            available = schur_targets(physical)
            for d,h in product(range(2),repeat=2):
                assert (logical_witness(helpers,p,q,h,d) is not None) == (d + 6*h in available)
                logical += 1
    bip = make_graph(7, [(0,4),(0,5),(0,6),(1,2),(1,5),(1,6),(2,3),(3,4),(3,5)])
    assert 0 in schur_targets(bip) and set(schur_targets(bip,diagonals=False)) == {2,4,6}
    barrier = make_graph(8,[(0,1),(0,5),(0,7),(1,2),(1,3),(1,4),(1,5),(1,7),
                            (2,4),(2,5),(2,6),(3,6),(3,7),(4,7),(5,7),(6,7)])
    assert 0 not in schur_targets(barrier)
    assert rooted_colors(barrier,(1,2,4),3) is None
    tails = [(0,3,2,0,3),(3,0,0,0,0),(0,2,0,3,1),(1,2,0,0,2),
             (0,1,3,3,2),(0,1,3,0,1),(0,0,1,0,0)]
    for kernel in range(1,8):
        basis = [r for r in range(1,8) if (r & kernel).bit_count() % 2 == 0][:2]
        roots = tuple(sum(((r >> i) & 1) << j for j,r in enumerate(basis)) for i in range(3))
        assert rooted_colors(barrier,roots,2,True) == tails[kernel-1]
        s = roots + tails[kernel-1]
        y = [xor(s[j] for j in bits(row)) for row in barrier]
        assert not any(y[:3]) and all(not a or b in (0,a) for a,b in zip(s,y))
    assert set(schur_targets(barrier)) == set(range(1,7))
    assert not any(all(not (x >> i & 1) or (row & x).bit_count()%2 == 0
                       for i,row in enumerate(barrier)) for x in range(7,256,8))
    print(count, "complete individual-target lists;", orbits, "LC and", pivots, "pivot orbit states;")
    print(logical, "logical root/slope comparisons; bipartite separation and all seven projected bases")
    print("eight-site obstruction's reachable labelled core edge masks:", sorted(schur_targets(barrier)))


if __name__ == '__main__':
    main()
