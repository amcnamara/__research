"""Finite checks for the raw Wirtinger graph contraction and visible integer carries."""

from itertools import combinations, product

from marked_twist_certificates import C, table
from unary_knot_routing import closure, prod_group


def grid_decomposition(h):
    # Compass order up, right, down, left. Consecutive boundary half-edges are capped.
    directions = ((-1, 0), (0, 1), (1, 0), (0, -1))
    vertices = list(product(range(h), repeat=2))
    segments = {}
    next_segment = 0
    for y, x in vertices:
        for k, (dy, dx) in enumerate(directions):
            if (y, x, k) in segments:
                continue
            yy, xx = y+dy, x+dx
            if 0 <= yy < h and 0 <= xx < h:
                segments[y, x, k] = segments[yy, xx, (k+2) % 4] = next_segment
                next_segment += 1
    exterior = ([(0, x, 0) for x in range(h)]
                + [(y, h-1, 1) for y in range(h)]
                + [(h-1, x, 2) for x in reversed(range(h))]
                + [(y, 0, 3) for y in reversed(range(h))])
    for a, b in zip(exterior[::2], exterior[1::2]):
        segments[a] = segments[b] = next_segment
        next_segment += 1
    scopes = {v: tuple(segments[*v, k] for k in range(4)) for v in vertices}
    # Start with a path decomposition of the crossing graph including its exterior caps.
    bags = [{(y, x) for x in (i, i+1) for y in range(h)} for i in range(h-1)]
    for s in range(next_segment):
        endpoints = {(y, x) for (y, x, k), label in segments.items() if label == s}
        assert any(endpoints <= bag for bag in bags)
    parents = list(range(next_segment))

    def root(s):
        while s != parents[s]:
            parents[s] = parents[parents[s]]
            s = parents[s]
        return s

    for (y, x), scope in scopes.items():
        k = (x + y) % 2
        parents[root(scope[k])] = root(scope[k+2])
    raw_bags = [{root(s) for v in bag for s in scopes[v]} for bag in bags]
    raw_scopes = [{root(s) for s in scope} for scope in scopes.values()]
    assert all(any(scope <= bag for bag in raw_bags) for scope in raw_scopes)
    for raw in {root(s) for s in parents}:
        path = [j for j, bag in enumerate(raw_bags) if raw in bag]
        assert path and max(path)-min(path)+1 == len(path)
    return len(raw_scopes)


def check_carries():
    c = C[0]
    values = [d for d in C if table[d][c] == table[c][d]]
    d0, d1 = values[:2]
    anchors = next(anchors for anchors in combinations(C, 3) if len(closure(anchors)) == 60)
    rows = encodings = 0
    for prime, degree in product((2, 3), (2, 3)):
        for signs in product((-1, 1), repeat=degree):
            for rhs in range(prime):
                legal = [a for a in product(range(prime), repeat=degree)
                         if (sum(s*x for s,x in zip(signs,a))-rhs) % prime == 0]
                carries = [(sum(s*x for s,x in zip(signs,a))-rhs)//prime for a in legal]
                for index, a in enumerate(legal):
                    bits = [int(i == index) for i in range(len(legal))]
                    display = [d1 if hit else d0 for hit in bits]
                    packet = [c] + [x for x in (*anchors, *display) for _ in range(2)] + [c]
                    assert prod_group(packet) == 0 and len(closure(packet)) == 60
                    assert all(packet[i] == packet[i+1] for i in range(1, len(packet)-1, 2))
                    readout = [int(packet[1+2*(len(anchors)+i)] == d1) for i in range(len(legal))]
                    assert sum(readout) == 1
                    for j, x in enumerate(a):
                        for bit in range((prime-1).bit_length()):
                            assert x >> bit & 1 == sum(hit for hit, b in zip(readout, legal)
                                                        if b[j] >> bit & 1)
                    lhs = sum(s*x for s,x in zip(signs,a))
                    assert lhs - prime*sum(hit*t for hit,t in zip(readout,carries)) == rhs
                    encodings += 1
                rows += 1
    return rows, encodings


if __name__ == '__main__':
    print('raw scopes in valid contracted grid decompositions', sum(grid_decomposition(h) for h in range(2,10)))
    print('local signed arithmetic rows and raw displayed tuples', check_carries())
