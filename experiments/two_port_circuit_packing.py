"""Finite tests for two-port circuit packing; no linkage oracle is used."""

from itertools import combinations, permutations, product
from random import Random


def xor(values):
    result = 0
    for x in values:
        result ^= x
    return result


def det(a, b):
    return (a & 1) * (b >> 1) ^ (a >> 1) * (b & 1)


def apply(matrix, vector):
    return (matrix[0] if vector & 1 else 0) ^ (matrix[1] if vector & 2 else 0)


def chord_words(n):
    # Generate every pairing, labeling by the earliest unpaired occurrence.
    word = [-1] * (2 * n)

    def extend(i):
        if i == n:
            yield tuple(word)
            return
        first = word.index(-1)
        word[first] = i
        for j in range(first + 1, len(word)):
            if word[j] == -1:
                word[j] = i
                yield from extend(i + 1)
                word[j] = -1
        word[first] = -1

    return extend(0)


def neighborhood(word):
    data = []
    for i in range(len(word) // 2):
        a = word.index(i)
        b = word.index(i, a + 1)
        interval = word[a + 1:b]
        data.append([j for j in set(interval) if interval.count(j) == 1])
    return data


def edges(word):
    return [(symbol, word[(i + 1) % len(word)]) for i, symbol in enumerate(word)]


def visits(word):
    return [[j for i, v in enumerate(word) if v == site
             for j in ((i - 1) % len(word), i)] for site in range(len(word) // 2)]


def arc_labels(visits_by_site, p):
    result = [[0, 0] for _ in range(2 * len(p))]
    for ends, (a, b) in zip(visits_by_site, p):
        for e in ends[:2]:
            result[e][0] ^= a
            result[e][1] ^= b
    return result


def charge(labels, colors):
    return xor(apply(row, c) for row, c in zip(labels, colors))


def even(indices, colors):
    return all(sum(colors[e] == c for e in indices) % 2 == 0 for c in set(colors[e] for e in indices))


def propagated(word, spins, start=0):
    result = []
    c = start
    for i in word:
        c ^= spins[i]
        result.append(c)
    assert c == start
    return result


def components_of_colors(edge_list, colors):
    incident = {}
    for i, (a, b) in enumerate(edge_list):
        for v in (a, b):
            incident.setdefault((v, colors[i]), []).append(i)
    unseen = set(range(len(colors)))
    count = 0
    while unseen:
        count += 1
        stack = [unseen.pop()]
        while stack:
            e = stack.pop()
            for v in edge_list[e]:
                for f in incident[v, colors[e]]:
                    if f in unseen:
                        unseen.remove(f)
                        stack.append(f)
    return count


def check_words():
    rng = Random(41429)
    word_count = spin_count = inverse_count = targets = 0
    for n in range(1, 5):
        for word in chord_words(n):
            word_count += 1
            adj = neighborhood(word)
            edge_list = edges(word)
            port = visits(word)
            k = 1 + word_count % 3
            p = [(rng.randrange(1 << k), rng.randrange(1 << k)) for _ in range(n)]
            labels = arc_labels(port, p)
            best = {}
            legal_count = 0
            for s in product(range(4), repeat=n):
                spin_count += 1
                outside = [xor(s[j] for j in neighbors) for neighbors in adj]
                q = [det(x, v) for x, v in zip(s, outside)]
                col = propagated(word, s, word_count % 4)
                assert [not even(indices, col) for indices in port] == q
                assert charge(labels, col) == charge(p, s)
                for i, indices in enumerate(port):
                    a, b, c, d = [col[e] for e in indices]
                    assert a ^ b == c ^ d == s[i] and a ^ d == outside[i]
                if not any(q):
                    legal_count += 1
                    target = charge(p, s)
                    number = components_of_colors(edge_list, col)
                    best[target] = min(best.get(target, number), number)
            assert max(best.values()) <= k + 1
            targets += len(best)
            if n <= 3:
                count = 0
                for col in product(range(4), repeat=2 * n):
                    inverse_count += 1
                    if all(even(indices, col) for indices in port):
                        count += 1
                        s = [col[e[0]] ^ col[e[1]] for e in port]
                        assert propagated(word, s, col[-1]) == list(col)
                assert count == 4 * legal_count
    return word_count, spin_count, inverse_count, targets


def check_sharpness():
    for k in range(1, 7):
        word = tuple(range(k)) + tuple(reversed(range(k)))
        edge_list = edges(word)
        assert not any(neighborhood(word))
        for s in product((1, 3), repeat=k):
            col = propagated(word, s)
            assert components_of_colors(edge_list, col) == k + 1


def transpose(matrix):
    a, b = matrix
    return ((a & 1) + 2 * (b & 1), (a >> 1) + 2 * (b >> 1))


def compose(a, b):
    return (apply(a, b[0]), apply(a, b[1]))


def gauges(joins, n):
    identity = (1, 2)
    target = (2, 1)
    gl = tuple(permutations((1, 2, 3), 2))
    chart = [None] * n
    for root in range(n):
        if chart[root] is not None:
            continue
        chart[root] = identity
        stack = [root]
        while stack:
            i = stack.pop()
            for j in range(n):
                if (i, j) not in joins:
                    continue
                transform = compose(transpose(chart[i]), joins[i, j])
                matches = [t for t in gl if compose(transform, t) == target]
                if not matches or (chart[j] is not None and chart[j] != matches[0]):
                    return None
                if chart[j] is None:
                    chart[j] = matches[0]
                    stack.append(j)
    return chart


def check_gauge():
    gl = tuple(permutations((1, 2, 3), 2))
    count = 0
    for triangle in product(gl, repeat=3):
        joins = {}
        for (i, j), value in zip(combinations(range(3), 2), triangle):
            joins[i, j] = value
            joins[j, i] = transpose(value)
        known = any(
            all(compose(compose(transpose(t[i]), joins[i, j]), t[j]) == (2, 1)
                for i, j in combinations(range(3), 2))
            for t in [((1, 2), a, b) for a in gl for b in gl])
        assert bool(gauges(joins, 3)) == known
        count += 1
    assert gauges({(0, 1): (1, 0), (1, 0): (1, 0)}, 2) is None
    return count + 1


def boundary_double(word, marked, labels):
    """Each doubled edge stores source-label contribution and boundary-pin position."""
    result = []
    direct = []
    n = len(word) // 2
    for e, (u, v) in enumerate(edges(word)):
        if u in marked and v in marked:
            direct.append(e)
        elif u in marked or v in marked:
            w = v if u in marked else u
            result.append((w, w + n, labels[e], e))
        else:
            result.append((u, v, labels[e], None))
            result.append((u + n, v + n, (0, 0), None))
    return result, direct


def check_doubling():
    # Compare the complete boundary relation, before testing any local predicates on X.
    rng = Random(13519)
    cases = 0
    for n, count in ((1, 1), (2, 3), (3, 5)):
        for word in list(chord_words(n))[:count]:
            for h in range(1, n + 1):
                for chosen in combinations(range(n), h):
                    marked = set(chosen)
                    port = visits(word)
                    labels = [(rng.randrange(4), rng.randrange(4)) for _ in range(2 * n)]
                    free_bound = sorted(set(e for i in marked for e in port[i]))
                    expected = set()
                    for col in product(range(4), repeat=2 * n):
                        if all(even(es, col) for i, es in enumerate(port) if i not in marked):
                            expected.add((tuple(col[e] for e in free_bound), charge(labels, col)))
                    doubled, direct = boundary_double(word, marked, labels)
                    indices = {}
                    for e, (u, v, label, pin) in enumerate(doubled):
                        for w in (u, v):
                            indices.setdefault(w, []).append(e)
                    # A prescribed direct edge can be treated as one independent variable.
                    # Enumerate on the small double using parity to fix last incident edges.
                    matrix = [row[2] for row in doubled]
                    obtained = set()
                    assigned = [-1] * len(doubled)

                    def visit(i):
                        if i == len(assigned):
                            pin = {row[3]: c for row, c in zip(doubled, assigned) if row[3] is not None}
                            base = charge(matrix, assigned)
                            for d in product(range(4), repeat=len(direct)):
                                pin.update(zip(direct, d))
                                val = base ^ charge([labels[e] for e in direct], d)
                                obtained.add((tuple(pin[e] for e in free_bound), val))
                            return
                        for c in range(4):
                            assigned[i] = c
                            if all(even(es, assigned) for es in indices.values() if max(es) == i):
                                visit(i + 1)
                        assigned[i] = -1

                    visit(0)
                    assert obtained == expected
                    cases += 1
    return cases


def splits(graph, v):
    """Smooth each pairing of the four ends at v, preserving connected tour graphs."""
    untouched = []
    ends = []
    # Vertices (edge index, end index) name local half-edges, negative end index an outside end.
    neck = {}
    outside = {}
    for i, (u, w, weight) in enumerate(graph):
        if v not in (u, w):
            untouched.append((u, w, weight))
            continue
        a, b = (i, 0), (i, 1)
        for port, node in ((a, u), (b, w)):
            if node == v:
                ends.append(port)
            else:
                outside[port] = node
        neck[a] = (b, weight)
        neck[b] = (a, weight)
    for j in range(1, 4):
        rest = [p for p in range(1, 4) if p != j]
        pairs = ((ends[0], ends[j]), (ends[rest[0]], ends[rest[1]]))
        turn = {p: q for a, b in pairs for p, q in ((a, b), (b, a))}
        walked = set()
        outcome = untouched.copy()
        for start, source in outside.items():
            if start in walked:
                continue
            current, total = start, 0
            while True:
                partner, label = neck[current]
                total ^= label
                walked.update((current, partner))
                if partner in outside:
                    outcome.append((source, outside[partner], total))
                    break
                current = turn[partner]
        if len(walked) != len(neck):
            continue
        if components_of_colors([e[:2] for e in outcome], [0] * len(outcome)) == 1:
            yield tuple(sorted((min(a, b), max(a, b), w) for a, b, w in outcome))


def check_small_targets():
    rng = Random(50241)
    cases = 0
    for n in (2, 3, 4):
        for word in list(chord_words(n))[:15]:
            adj = neighborhood(word)
            for k in (1, 2):
                matrices = [(rng.randrange(1 << k), rng.randrange(1 << k))
                            for _ in range(2 * n)]
                source_answers = set()
                for s in product(range(4), repeat=n):
                    if any(det(s[i], xor(s[j] for j in neighbors)) for i, neighbors in enumerate(adj)):
                        continue
                    for start in range(4):
                        source_answers.add(charge(matrices, propagated(word, s, start)))
                graph = tuple((u, v, a + (b << k))
                              for (u, v), (a, b) in zip(edges(word), matrices))
                current = {graph}
                for _ in range(n - k):
                    current = {small for g in current for v in set(it for e in g for it in e[:2])
                               for small in splits(g, v)}
                target_answers = set()
                for g in current:
                    incidence = {}
                    for i, (u, v, _) in enumerate(g):
                        for z in (u, v):
                            incidence.setdefault(z, []).append(i)
                    weights = [(z & ((1 << k) - 1), z >> k) for _, _, z in g]
                    for c in product(range(4), repeat=len(g)):
                        if all(even(p, c) for p in incidence.values()):
                            target_answers.add(charge(weights, c))
                # A smaller target (r<k) also expands to a k-vertex smoothing here.
                assert target_answers == source_answers
                cases += 1
    return cases


def check_raw_recovery():
    rng = Random(9481)
    gl = tuple(permutations((1, 2, 3), 2))
    cases = 0
    for n in range(4, 8):
        for _ in range(75):
            word = list(range(n)) * 2
            rng.shuffle(word)
            neighbors = [set(row) for row in neighborhood(word)]
            if not all(neighbors):
                continue
            if any(not ((neighbors[i] ^ neighbors[j]) - {i, j})
                   for i, j in combinations(range(n), 2)):
                continue
            r = rng.randrange(3, 7)
            site = [v // (2*r) for v in range(2*r*n)]
            kind = [(v // r) % 2 for v in range(2*r*n)]
            charts = [rng.choice(gl) for _ in range(n)]
            rows = [0] * len(site)
            for i, j in combinations(range(len(site)), 2):
                if site[i] == site[j]:
                    adjacent = kind[i] != kind[j] and i % r == j % r
                else:
                    adjacent = (site[j] in neighbors[site[i]] and
                                det(charts[site[i]][kind[i]], charts[site[j]][kind[j]]))
                if adjacent:
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            for i, j in combinations(range(len(site)), 2):
                assert ((rows[i] ^ rows[j]).bit_count() <= 2) == (i // r == j // r)
            for a, b in combinations(range(2*n), 2):
                values = {(rows[i] >> j) & 1 for i in range(a*r,(a+1)*r)
                          for j in range(b*r, (b+1)*r)}
                assert (len(values) == 2) == (a // 2 == b // 2)
            cases += 1
    assert cases > 0
    return cases


if __name__ == "__main__":
    print("words, spins, inverse colorings, compressed targets:", check_words())
    check_sharpness()
    print("sharp chains through rank six; gauge instances:", check_gauge())
    print("full doubled boundary relations:", check_doubling())
    print("unannotated graph recoveries:", check_raw_recovery())
    assert all((det(a + 2, c + 2*b) == 0) == (c == a*b)
               for a, b, c in product(range(2), repeat=3))
    print("all eight AND gate rows; complete small full-immersion target lists:", check_small_targets())
