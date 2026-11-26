"""Check signed occurrence determinants, bordered rank recognition and tour splits."""

from itertools import combinations, product
from random import Random

from surface_parity_flows import det


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return list(pivots.values())


def diagram(word):
    n = len(word) // 2
    pairs = [tuple(i for i, v in enumerate(word) if v == j) for j in range(n)]
    graph = [0] * n
    for i, j in combinations(range(n), 2):
        a, b = pairs[i]
        p, q = pairs[j]
        if (a < p < b) != (a < q < b):
            graph[i] |= 1 << j
            graph[j] |= 1 << i
    return pairs, graph


def qvalue(graph, x):
    return sum((x & graph[i] & ((1 << i) - 1)).bit_count() for i in bits(x)) % 2


def occurrence_ports(word):
    pairs, graph = diagram(word)
    size = len(word)
    ports = [None] * size
    # The second entry in (edge, active) specifies when this endpoint owns its column.
    for i, (a, b) in enumerate(pairs):
        forward, back = size + 2*i, size + 2*i + 1
        ports[a] = [((a - 1) % size, 0), (forward, 1), (back, 0), (a, 1)]
        ports[b] = [((b - 1) % size, 0), (back, 1), (forward, 0), (b, 1)]
    ends = [[None, None] for _ in range(2 * size)]
    for v, local in enumerate(ports):
        for j, (e, value) in enumerate(local):
            ends[e][value] = 4*v + j
    return pairs, graph, ends


def inversion(positions):
    return sum(u > v for u, v in combinations(positions, 2)) % 2


def lifts(word):
    pairs, graph, ends = occurrence_ports(word)
    size = len(word)
    number = len(ends)
    for x in range(1 << len(pairs)):
        if any((graph[i] & x).bit_count() % 2 for i in bits(x)):
            continue
        for initial in (0, 1):
            y, last = 0, initial
            for t, i in enumerate(word):
                last ^= x >> i & 1
                y |= last << t
            choices = []
            for i, (a, _) in enumerate(pairs):
                before = y >> ((a - 1) % size) & 1
                after = y >> a & 1
                choices.append((3, 0) if before == after else ((1,) if before > after else (2,)))
            for options in product(*choices):
                w = y | sum(p << (size + 2*i) for i, p in enumerate(options))
                pos = [ends[e][w >> e & 1] for e in range(number)]
                blocks = [[] for _ in range(size)]
                for p in pos:
                    blocks[p // 4].append(p % 4)
                weight = 1
                for block in blocks:
                    assert len(block) == 2
                    weight *= abs(block[0] - block[1])
                yield x, w, inversion(pos), weight


def signed_det_check(word, rng):
    pairs, graph, ends = occurrence_ports(word)
    count = len(ends)
    pi = [p[0] for p in ends]
    c = inversion(pi)
    h = 0
    for i in range(count):
        entry = pi[:]
        entry[i] = ends[i][1]
        h |= (c ^ inversion(entry)) << i
    actual = list(lifts(word))
    for x, y, sign, _ in actual:
        assert sign == c ^ ((y & h).bit_count() % 2) ^ qvalue(graph, x)
    for _ in range(4):
        char = rng.randrange(1 << len(pairs))
        phase = sum(3 << (len(word) + 2*i) for i in bits(char)) ^ h
        matrix = [[0] * count for _ in range(count)]
        for e in range(count):
            for bit in range(2):
                where = ends[e][bit]
                v, j = divmod(where, 4)
                s = -1 if bit and (phase >> e & 1) else 1
                matrix[2*v][e] += s
                matrix[2*v+1][e] += s * j
        result = (-1)**c * det(matrix)
        expected = sum((-1)**(qvalue(graph, x) ^ ((x & char).bit_count()%2)) * w
                       for x, _, _, w in actual)
        assert result == expected
    return len(actual), 4


def bordered(graph, readouts, color):
    n = len(graph)
    rows = []
    for i, neighbors in enumerate(graph):
        mask = color if color >> i & 1 else ~color
        row = neighbors & mask
        for j, query in enumerate(readouts):
            row |= ((query >> i) & 1) << (n + j)
        rows.append(row)
    return rows + readouts


def solve_binary_constraints(n, forbidden):
    """Each tuple forbids a pair of variable values. Repeated variables express a unit."""
    edges = [[] for _ in range(2*n)]
    for i, a, j, b in forbidden:
        edges[2*i + a].append(2*j + (1-b))
        edges[2*j + b].append(2*i + (1-a))
    def reach(start):
        stack = [start]
        seen = {start}
        while stack:
            u = stack.pop()
            for v in edges[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        return seen
    return all(2*i+1 not in reach(2*i) or 2*i not in reach(2*i+1) for i in range(n))


def test_rank_search(graph, readouts, r):
    n, k = len(graph), len(readouts)
    m = n + k
    want = 2*(k+r)
    for h in range(0, min(want, m) + 1, 2):
        for subset in combinations(range(m), h):
            subset_mask = sum(1 << i for i in subset)
            original = [v for v in subset if v < n]
            for colors in range(1 << len(original)):
                fixed = sum(((colors >> j) & 1) << i for j, i in enumerate(original))
                a = bordered(graph, readouts, fixed)
                block = [a[i] & subset_mask for i in subset]
                if len(basis(block)) < h:
                    continue
                # Map each row on S to its coordinates in the principal row basis.
                coords = {0: 0}
                for i, v in zip(subset, block):
                    coords.update({key ^ v: val | (1 << i) for key, val in list(coords.items())})
                forbidden = []
                failed = False
                rest = [i for i in range(m) if i not in subset]
                for i, j in combinations(rest, 2):
                    vars_ = [v for v in [i, j] if v < n]
                    for vals in product([0, 1], repeat=len(vars_)):
                        mask = fixed | sum(bit << v for bit, v in zip(vals, vars_))
                        temp = bordered(graph, readouts, mask)
                        pred = (coords[temp[i] & subset_mask] & temp[j]).bit_count()%2
                        if pred != (temp[i] >> j & 1):
                            if not vars_:
                                failed = True
                            else:
                                forbidden.append((vars_[0], vals[0], vars_[-1], vals[-1]))
                if not failed and solve_binary_constraints(n, forbidden):
                    return True
    return False


def check_genus(word):
    pairs, graph = diagram(word)
    n = len(pairs)
    for mask in range(1 << n):
        restricted = [v for v in word if mask >> v & 1]
        m = len(restricted) // 2
        if not m:
            continue
        # Boundary permutation for a disk with untwisted bands in the prescribed order.
        other = {}
        for v in set(restricted):
            a, b = [i for i, w in enumerate(restricted) if w == v]
            other[a], other[b] = b, a
        seen = set()
        components = 0
        for v in range(2*m):
            if v in seen:
                continue
            components += 1
            while v not in seen:
                seen.add(v)
                v = (other[v] + 1) % (2*m)
        assert len(basis(graph[i] & mask for i in bits(mask))) == m + 1 - components


def check_obstruction():
    labels = [3, 6, 4, 0, 0, 1]
    arcs = [(0,1),(1,2),(2,0)] * 2
    def signature(edges):
        ans = 0
        for e in edges:
            ans ^= labels[e]
        return ans
    directed = set()
    for s in range(64):
        edges = list(bits(s))
        if all(sum(arcs[e][0] == v for e in edges) == sum(arcs[e][1] == v for e in edges)
               for v in range(3)):
            directed.add(signature(edges))
    assert directed == {0, 1, 2, 4, 7}
    tours = [[0,3], [2,1,4,5]]
    assert sorted(tours[0] + tours[1]) == list(range(6))
    for tour in tours:
        at = 0
        for e in tour:
            a, b = arcs[e]
            assert at in (a,b)
            at = a + b - at
        assert at == 0 and signature(tour) == 3


def main():
    rng = Random(26106776)
    total = queries = rank_checks = 0
    for n in range(1, 7):
        for _ in range(12):
            word = list(range(n)) * 2
            rng.shuffle(word)
            count, num = signed_det_check(word, rng)
            total += count
            queries += num
            check_genus(word)
            if n <= 5:
                graph = diagram(word)[1]
                for count_ in [1, 2]:
                    rows = basis(rng.randrange(1 << n) for _ in range(count_))
                    best = min(len(basis(bordered(graph, rows, t))) for t in range(1 << n))
                    for r in [0, 1]:
                        assert test_rank_search(graph, rows, r) == (best <= 2*(len(rows)+r))
                        rank_checks += 1
    check_obstruction()
    print(total, "lift signs,", queries, "exact determinants,", rank_checks, "rank searches")
    print("72 ribbon-diagram checks at every color subset and doubled triangle obstruction passed")


if __name__ == "__main__":
    main()
