"""Finite checks for marked chords, signed incidences and four-regular factors."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

from quadratic_pair_dichotomy import bits, image, parity


def chord_graph(word):
    positions = defaultdict(list)
    for i, v in enumerate(word):
        positions[v].append(i)
    rows = [0]*len(positions)
    for v, (a, b) in positions.items():
        for t in word[a+1:b]:
            rows[v] ^= 1 << t
    return rows


def incidences(word, marks):
    seen, sign = set(), []
    for v in word:
        sign.append(-1 if v in seen and (marks >> v & 1) else 1)
        seen.add(v)
    m = len(word)
    return [((v, sign[t]), (word[(t+1) % m], -sign[(t+1) % m]))
            for t,v in enumerate(word)]


def balanced(edges, selected):
    totals = Counter()
    for i in bits(selected):
        for v, sign in edges[i]:
            totals[v] += sign
    return not any(totals.values())


def toggle_word(word, f):
    result = 0
    for t, v in enumerate(word):
        if ((f >> t) ^ (f >> ((t-1) % len(word)))) & 1:
            result |= 1 << v
    return result


def signed_to_diagram(edges):
    ports = defaultdict(lambda: [[], []])
    for i, edge in enumerate(edges):
        for h, (v, s) in enumerate(edge):
            ports[v][int(s == 1)].append(2*i+h)
    pair = {}
    for minus, plus in ports.values():
        assert len(minus) == len(plus) == 2
        for a, b in zip(minus, plus):
            pair[a], pair[b] = b, a
    while True:
        components, cycles = {}, []
        for start in range(2*len(edges)):
            if start in components:
                continue
            walk, q = [], start
            while q not in components:
                components[q] = components[q ^ 1] = len(cycles)
                walk.append(q)
                q = pair[q ^ 1]
            cycles.append(walk)
        if len(cycles) == 1:
            break
        for left, _ in ports.values():
            a, b = left
            if components[a] != components[b]:
                c, d = pair[a], pair[b]
                pair[a], pair[d], pair[b], pair[c] = d, a, c, b
                break
        else:
            raise AssertionError('disconnected signed input')
    visits, order, occurrence_signs = [], [], defaultdict(list)
    for q in cycles[0]:
        i,h = divmod(q, 2)
        v,s = edges[i][h]
        visits.append(v)
        order.append(i)
        occurrence_signs[v].append(s)
    marks = sum(1 << v for v, vals in occurrence_signs.items() if vals[0] != vals[1])
    return visits, order, marks


def split_at(edges, v):
    # Switch the other signs until every edge missing v has opposite ends.
    vertices = {u for edge in edges for u,_ in edge}
    adj = defaultdict(list)
    for (a,s), (b,t) in edges:
        if v not in (a,b):
            adj[a].append((b,-s*t))
            adj[b].append((a,-s*t))
    switch = {v: 1}
    for u in vertices - {v}:
        if u in switch:
            continue
        switch[u] = 1
        stack = [u]
        while stack:
            a = stack.pop()
            for b, factor in adj[a]:
                want = switch[a]*factor
                if b not in switch:
                    switch[b] = want
                    stack.append(b)
                elif switch[b] != want:
                    return None
    result = []
    for edge in edges:
        ends = [(u,s*switch[u]) for u,s in edge]
        if ends[0][1] == ends[1][1]:
            h = next(i for i,(u,s) in enumerate(ends) if u == v)
            ends[h] = (max(vertices)+1, -ends[h][1])
        result.append(ends)
    assert balanced(result,(1 << len(edges))-1)
    return result


def port_projection(edges, selected):
    # Local identity matching is forced at absent arcs. Enumerate internal pairings
    # of the remaining opposite-sign half-edges (including distinct ends of loops).
    local = defaultdict(list)
    for i in bits(selected):
        for u,s in edges[i]:
            local[u].append(s)
    def pairings(signs):
        if not signs:
            return 1
        return sum(pairings(signs[1:j]+signs[j+1:]) for j in range(1,len(signs))
                   if signs[0] == -signs[j])
    count = 1
    for signs in local.values():
        count *= pairings(signs)
    return count


def rational_rank(rows):
    pivots = {}
    for row in rows:
        v = [Fraction(x) for x in row]
        for i,p in sorted(pivots.items()):
            coeff = v[i]
            if coeff:
                v = [a-coeff*b for a,b in zip(v,p)]
        if any(v):
            i = next(i for i,x in enumerate(v) if x)
            pivots[i] = [x/v[i] for x in v]
    return len(pivots)


def rectangles():
    matches = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
    rows = []
    for (a,b), pairs in zip(combinations(range(3),2), matches):
        for x,y in pairs:
            row = [0]*12
            for i,j,val in [(a,x,1),(a,y,-1),(b,x,-1),(b,y,1)]:
                row[4*i+j] = val
            rows.append(row)
    assert rational_rank(rows) == 6
    edges = [tuple((j,row[i]) for j,row in enumerate(rows) if row[i]) for i in range(12)]
    assert all(len(edge)==2 for edge in edges)
    assert all(split_at(edges,v) is None for v in range(6))
    word, order, marks = signed_to_diagram(edges)
    ordered = incidences(word,marks)
    count = 0
    for f in range(1 << 12):
        # Normalize the first row-vertex potential to zero in K3,4.
        right = [f >> j & 1 for j in range(4)]
        left = [right[0]-(f >> (4*i) & 1) for i in range(3)]
        potential = all((f >> (4*i+j) & 1) == right[j]-left[i] for i,j in product(range(3),range(4)))
        ft = sum((f >> i & 1) << t for t,i in enumerate(order))
        assert balanced(edges,f) == potential == balanced(ordered,ft)
        count += potential
    return count


def check():
    rng = Random(981572)
    metrics = Counter()
    for n in range(2,6):
        for test in range(8):
            word = list(range(n))*2
            rng.shuffle(word)
            rows = chord_graph(word)
            v = rng.randrange(n)
            marks = (rng.getrandbits(n) if test % 2 else rows[v] ^ (rng.randrange(2) << v))
            signed = incidences(word,marks)
            new_word, order, new_marks = signed_to_diagram(signed)
            new_edges = incidences(new_word,new_marks)
            split = split_at(signed,v)
            if test % 2 == 0:
                assert split is not None
            labels = [rng.randrange(4) for _ in word]
            full_label = image(labels,(1 << len(word))-1)
            spectrum = set()
            special = sum((1 ^ parity(r)) << i for i,r in enumerate(rows))
            factors = incidences(word,special)
            reference = sum(1 << t for t in range(0,len(word),2))
            owners = defaultdict(int)
            for t,vertex in enumerate(word):
                owners[vertex] += 1
            witnesses = Counter()
            for f in range(1 << len(word)):
                ft = sum((f >> i & 1) << t for t,i in enumerate(order))
                ok = balanced(signed,f)
                assert ok == balanced(new_edges,ft)
                assert ok == bool(port_projection(signed,f))
                metrics['signed_masks'] += 1
                if split is not None:
                    assert ok == balanced(split,f)
                    metrics['split_masks'] += 1
                if ok:
                    witnesses[toggle_word(word,f)] += 1
                    spectrum.add(image(labels,f))
                degree = Counter(u for i in bits(reference ^ f) for u,_ in factors[i])
                assert balanced(factors,f) == all(degree[u] == 2 for u in owners)
                metrics['factor_masks'] += 1
            expected = {w for w in range(1<<n) if all(parity(rows[i]&w)==(marks >> i & 1) for i in bits(w))}
            assert set(witnesses)==expected and set(witnesses.values())=={2}
            assert spectrum == {d^full_label for d in spectrum}
            metrics['diagrams'] += 1
    return dict(sorted(metrics.items()))


def check_pivot():
    checks = 0
    for n in range(1,5):
        pairs = list(combinations(range(n),2))
        for mask in range(1 << len(pairs)):
            rows = [0]*n
            for j in bits(mask):
                a,b = pairs[j]
                rows[a] |= 1 << b
                rows[b] |= 1 << a
            for v,neighbors in enumerate(rows):
                marks = neighbors | (1 << v)
                altered = [row ^ ((neighbors ^ (1 << i)) if neighbors >> i & 1 else 0)
                           for i,row in enumerate(rows)]
                for x in range(1 << n):
                    legal = all(parity(rows[i]&x) == (marks >> i & 1) for i in bits(x))
                    y = x & ~(1 << v)
                    reduced = all(not parity(altered[i] & y) for i in bits(y))
                    assert legal == (reduced and (x >> v & 1) == parity(neighbors & y))
                    checks += 1
    return checks


if __name__ == '__main__':
    print(check())
    print('K3,4 signed rectangle example, binary fluxes', rectangles(), 'of 4096')
    print('arbitrary graph closed-neighborhood pivots', check_pivot())
