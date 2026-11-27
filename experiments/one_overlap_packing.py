"""Independent-set, fractional-prism, and single-overlap cubic packing controls."""

from collections import Counter, defaultdict
from itertools import combinations, product

from uniform_thirds_cover import cases, proper_witness


def prism(n, h, s, t):
    edges = [(3*v+i, 3*v+j) for v in range(n) for i, j in combinations(range(3), 2)]
    edges += [(3*v+i, 3*w+i) for v, w in h for i in range(3)]
    return edges + [(3*s, 3*t)]


def scalar(edges, colors):
    occurrences = defaultdict(list)
    rows = []
    flow = []

    def column(label):
        flow.append(label)
        return len(flow)-1

    for u, v in edges:
        a, b = colors[u]+1, colors[v]+1
        slack = column(a ^ b)
        for _ in range(3):
            i, j = column(a), column(b)
            occurrences[u].append(i)
            occurrences[v].append(j)
            rows.append([i, j, slack])
    for terminals in occurrences.values():
        for shift in (0, 1):
            for start in range(0, len(terminals), 3):
                group = [terminals[(start+shift+k) % len(terminals)] for k in range(3)]
                left, right = [column(a) for a in sorted({1, 2, 3}-{flow[group[0]]})]
                rows += [[k, left, right] for k in group]
    assert len(rows) == len(flow)
    assert Counter(i for row in rows for i in row) == {i: 3 for i in range(len(flow))}
    assert all(flow[i] ^ flow[j] ^ flow[k] == 0 for i, j, k in rows)
    return rows, flow


def extends_fixed(rows, cover):
    neighbors = defaultdict(set)
    for row in rows:
        a, b = [i for i in row if i not in cover]
        neighbors[a].add(b)
        neighbors[b].add(a)
    side = {}
    for root in neighbors:
        if root in side:
            continue
        stack = [root]
        side[root] = 0
        while stack:
            v = stack.pop()
            for w in neighbors[v]:
                if w not in side:
                    side[w] = 1-side[v]
                    stack.append(w)
                elif side[w] == side[v]:
                    return False
    return True


def check():
    counts = Counter()
    for n, edges, near, _ in cases():
        s, t = next((v, w) for v, w in edges if near[v] == near[w])
        h = [e for e in edges if e != (s, t)]
        reached = {s}
        for _ in range(n):
            reached |= {x for e in h if reached.intersection(e) for x in e}
        if len(reached) != n:
            continue
        j = prism(n, h, s, t)
        colors = [(a+i) % 3 for a in near for i in range(3)]
        rows, flow = scalar(j, colors)
        assert flow.count(0) == 1
        p, q = [{v for v, a in enumerate(flow) if a in (0, c)} for c in ({1, 2, 3}-{near[s]+1})]
        assert len(p & q) == 1
        assert all(len(p.intersection(r)) == len(q.intersection(r)) == 1 for r in rows)
        assert not extends_fixed(rows, p) and not extends_fixed(rows, q)
        signed = [1-int(i in p)-int(i in q) for i in range(len(rows))]
        assert signed.count(-1) == 1 and all(sum(signed[i] for i in row) == 1 for row in rows)
        witness = proper_witness(n, edges)
        if witness is not None:
            rpos, corrected = scalar(j, [(a+i) % 3 for a in witness for i in range(3)])
            assert rpos == rows and 0 not in corrected
            assert all({corrected[i] for i in row} == {1, 2, 3} for row in rows)
            counts['positive'] += 1
        else:
            counts['negative'] += 1
        counts['raw rows'] += len(rows)
        if n <= 6:
            # A stable set chooses one layer or no layer independently in each triangle.
            found = False
            for word in product(range(-1, 3), repeat=n):
                if any(word[v] == word[w] >= 0 for v, w in h) or word[s] == word[t] == 0:
                    continue
                found |= word[s] == 0 and -1 not in word
                if witness is None:
                    assert int(word[s] == 0) <= word.count(-1)
                    counts['negative cut checks'] += 1
            assert found == (witness is not None)
    return counts


if __name__ == '__main__':
    print(dict(check()))
