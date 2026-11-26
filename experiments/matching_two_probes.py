"""Finite checks for perfect-matching probes, derivatives and local shortcuts."""

from functools import lru_cache
from itertools import combinations
from random import Random


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def matchings(n, edges):
    incidence = [[] for _ in range(n)]
    for e, (u, v) in enumerate(edges):
        incidence[u].append((v, e))
        incidence[v].append((u, e))

    @lru_cache(None)
    def visit(vertices):
        if not vertices:
            return (0,)
        u = (vertices & -vertices).bit_length() - 1
        out = []
        for v, e in incidence[u]:
            if vertices >> v & 1:
                out.extend((1 << e) | rest
                           for rest in visit(vertices ^ (1 << v) ^ (1 << u)))
        return tuple(out)
    return visit


def poly_value(terms, word):
    return sum(t & word == t for t in terms) % 2


def switch_query(n, edges, terms, stats):
    """Derivative oracle, using exhaustive linear/ordinary matching on tiny inputs."""
    visit = matchings(n, edges)
    endpoints = [(1 << u) | (1 << v) for u, v in edges]
    halves = {}
    for i, j in combinations(range(len(edges)), 2):
        if endpoints[i] & endpoints[j]:
            continue
        halves.setdefault(endpoints[i] | endpoints[j], []).append((1 << i) | (1 << j))

    def find(vertices, query):
        words = visit(vertices)
        if not words or not query:
            return None
        if poly_value(query, words[0]):
            return words[0]
        if max(t.bit_count() for t in query) <= 1:
            return next((w for w in words if poly_value(query, w)), None)
        for cut, opts in halves.items():
            if cut & ~vertices:
                continue
            leave = vertices ^ cut
            private = sum(1 << e for e, uv in enumerate(endpoints) if not uv & ~leave)
            for left, right in combinations(opts, 2):
                deriv = set()
                for term in query:
                    pinned = term & ~private
                    if (pinned & left == pinned) != (pinned & right == pinned):
                        deriv.symmetric_difference_update([term & private])
                if not deriv:
                    continue
                stats[0] += 1
                assert max(t.bit_count() for t in deriv) < max(t.bit_count() for t in query)
                witness = find(leave, deriv)
                if witness is not None:
                    full = witness | left
                    if not poly_value(query, full):
                        full = witness | right
                    assert poly_value(query, full)
                    return full
        return None
    return find((1 << n) - 1, terms)


def check_flips(rng):
    total = 0
    stats = [0]
    for n in [3, 4, 5]:
        for which in range(20):
            if which % 2:
                # Nested neighborhoods, with a diagonal matching.
                caps = sorted(rng.randrange(n + 1) for _ in range(n))
                caps = [max(i + 1, cap) for i, cap in enumerate(caps)]
                edges = [(i, n + j) for i in range(n) for j in range(caps[i])]
                size = 2 * n
            else:
                # Complete or complete multipartite graphs have four-switch connectivity.
                colors = list(range(2 * n)) if which % 4 else [i % 3 for i in range(2 * n)]
                edges = [(u, v) for u, v in combinations(range(2 * n), 2)
                         if colors[u] != colors[v]]
                size = 2 * n
            words = matchings(size, edges)((1 << size) - 1)
            for deg in [2, 3]:
                for _ in range(8):
                    terms = set()
                    for _ in range(rng.randrange(1, 9)):
                        chosen = rng.sample(range(len(edges)), rng.randrange(deg + 1))
                        terms.symmetric_difference_update([sum(1 << e for e in chosen)])
                    actual = switch_query(size, edges, terms, stats)
                    assert (actual is not None) == any(poly_value(terms, w) for w in words)
                    if actual is not None:
                        assert actual in words and poly_value(terms, actual)
                    total += 1
    for n in range(3, 10):
        edges = [(i, n + j) for i in range(n) for j in range(min(n, i + 2))]
        words = matchings(2 * n, edges)((1 << (2 * n)) - 1)
        base = sum(1 << edges.index((i, n + i)) for i in range(n))
        bit1 = 1 << edges.index((n - 1, n))
        bit2 = 1 << edges.index((0, n + 1))
        fibers = [min(((w ^ base).bit_count() // 2 for w in words
                       if (bool(w & bit1) + 2 * bool(w & bit2)) == b), default=None)
                  for b in range(4)]
        assert fibers == [0, None, 2, n]
    return total, stats[0]


def cubic_path_expansion(n, edges):
    new_edges = [None] * len(edges)
    inner, nxt = [], 0
    ports = {}
    for u in range(n):
        incident = [e for e, uv in enumerate(edges) if u in uv]
        assert incident
        for i, e in enumerate(incident):
            ports[u, e] = nxt + 2 * i
        size = 2 * len(incident) - 1
        inner.extend((v, v + 1) for v in range(nxt, nxt + size - 1))
        nxt += size
    for e, (u, v) in enumerate(edges):
        new_edges[e] = ports[u, e], ports[v, e]
    return nxt, new_edges + inner


def cycle_basis(n, edges):
    """Fundamental cycles encoded as masks on the original edge list."""
    adjacent = [[] for _ in range(n)]
    basis = []
    for e, (u, v) in enumerate(edges):
        seen = {u: 0}
        stack = [u]
        while stack and v not in seen:
            x = stack.pop()
            for y, f in adjacent[x]:
                if y not in seen:
                    seen[y] = seen[x] ^ (1 << f)
                    stack.append(y)
        if v in seen:
            basis.append((1 << e) ^ seen[v])
        else:
            adjacent[u].append((v, e))
            adjacent[v].append((u, e))
    return basis


def check_cubic(rng):
    total = 0
    configs = 0
    for n in [4, 6, 8]:
        for _ in range(60):
            allowed = [(u, v) for u, v in combinations(range(n), 2) if u // 2 != v // 2]
            edges = [(i, i + 1) for i in range(0, n, 2)] + rng.sample(
                allowed, rng.randrange(min(len(allowed), 8) + 1))
            words = set(matchings(n, edges)((1 << n) - 1))
            size, all_edges = cubic_path_expansion(n, edges)
            baseline = (1 << (n // 2)) - 1
            # The canonical external matching lifts uniquely; solve only on its leftover.
            remaining = (1 << size) - 1
            for e in indices(baseline):
                a, b = all_edges[e]
                remaining ^= (1 << a) | (1 << b)
            inner = all_edges[len(edges):]
            extensions = matchings(size, inner)(remaining)
            assert len(extensions) == 1
            ref = baseline | (extensions[0] << len(edges))
            basis = cycle_basis(size, all_edges)
            stars = [sum(1 << e for e, uv in enumerate(all_edges) if v in uv)
                     for v in range(size)]
            clauses = [star for star in stars if star.bit_count() == 3]
            normal = [sum(((row >> e) & 1) << i for i, row in enumerate(basis))
                      for e in range(len(all_edges))]
            for star in clauses:
                x, y, z = [normal[e] for e in indices(star)]
                assert x ^ y ^ z == 0
            attainable = []
            for code in range(1 << len(basis)):
                w = ref
                for i in indices(code):
                    w ^= basis[i]
                configs += 1
                if all(w & clause != clause for clause in clauses):
                    assert all((w & s).bit_count() == 1 for s in stars)
                    attainable.append(w & ((1 << len(edges)) - 1))
            assert len(attainable) == len(set(attainable)) and set(attainable) == words
            total += 1
    return total, configs


def check_shortcuts():
    total = 0
    for size in range(2, 11):
        # An N-edge a_i b_i occupies positions 2i and 2i+1 on an alternating cycle.
        a = list(range(0, 2 * size, 2))
        b = list(range(1, 2 * size, 2))
        key = lambda x, y: tuple(sorted((x, y)))
        target = {key(a[i], b[i]) for i in range(size)}
        base = {key(b[i], a[(i + 1) % size]) for i in range(size)}
        def apply(intervals, chords):
            w = set(target)
            for i, j in intervals:
                w.difference_update(key(a[h], b[h]) for h in range(i, j + 1))
                w.update(key(b[h], a[h + 1]) for h in range(i, j))
            w.update(chords)
            occupied = [v for edge in w for v in edge]
            assert sorted(occupied) == list(range(2 * size))
            assert len(w - base) < len(target - base)
        for i, j in combinations(range(size), 2):
            apply([(i, j)], [key(a[i], b[j])])
            total += 1
        for i, j, h, l in combinations(range(size), 4):
            apply([(i, j), (h, l)], [key(a[i], a[h]), key(b[j], b[l])])
            total += 1
    return total


def check_moment_dp(rng):
    """Compare per-color representative moment spaces with exhaustive matchings."""
    total = 0
    for pairs in [3, 4, 5]:
        n = 2 * pairs
        root_edges = [(i, i + 1) for i in range(0, n, 2)]
        other = [e for e in combinations(range(n), 2) if e not in root_edges]
        for _ in range(15):
            edges = root_edges + [e for e in other if rng.randrange(4) != 0]
            colors = [rng.randrange(pairs) for _ in range(pairs)]
            incident = [[] for _ in range(n)]
            for e, (u, v) in enumerate(edges[pairs:], pairs):
                incident[u].append((v, e))
                incident[v].append((u, e))
            monomials = [0] + [1 << e for e in range(len(edges))]
            monomials.extend((1 << i) | (1 << j) for i, j in combinations(range(len(edges)), 2))

            @lru_cache(None)
            def moment(mask):
                return sum(1 << i for i, term in enumerate(monomials) if mask & term == term)

            def insert(basis, mask):
                v = moment(mask)
                while v:
                    p = v.bit_length() - 1
                    if p not in basis:
                        basis[p] = (v, mask)
                        return
                    v ^= basis[p][0]

            cycles = {}
            for start in range(n):
                initial = 1 << colors[start // 2]
                states = {(initial, start ^ 1): {}}
                insert(states[initial, start ^ 1], 1 << (start // 2))
                for used in range(1 << pairs):
                    for end in range(n):
                        if (used, end) not in states:
                            continue
                        for _, partial in states[used, end].values():
                            for v, edge in incident[end]:
                                if v == start:
                                    insert(cycles.setdefault(used, {}), partial ^ (1 << edge))
                                elif not used >> colors[v // 2] & 1:
                                    nxt = used | (1 << colors[v // 2]), v ^ 1
                                    insert(states.setdefault(nxt, {}),
                                           partial ^ (1 << edge) ^ (1 << (v // 2)))
            packed = {0: {}}
            insert(packed[0], 0)
            for used in range(1 << pairs):
                if used not in packed:
                    continue
                for add, candidates in cycles.items():
                    if used & add:
                        continue
                    for _, a in packed[used].values():
                        for _, b in candidates.values():
                            insert(packed.setdefault(used | add, {}), a ^ b)
            expected = {}
            reference = (1 << pairs) - 1
            for word in matchings(n, edges)((1 << n) - 1):
                diff = word ^ reference
                active = [colors[i] for i in indices(diff & reference)]
                if len(active) == len(set(active)):
                    used = sum(1 << c for c in active)
                    insert(expected.setdefault(used, {}), diff)
            assert packed.keys() == expected.keys()
            for used, basis in expected.items():
                computed = packed[used]
                assert len(computed) == len(basis)
                for _, word in basis.values():
                    insert(computed, word)
                assert len(computed) == len(basis)
            total += 1
    return total


def rank(values):
    pivots = {}
    for value in values:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def check_bipartite_slack(rng):
    count = 0
    families = 0
    for size in [3, 4, 5, 6, 7]:
        n = 2 * size
        for _ in range(50):
            # Union of (up to) three PMs directly supplies a subcubic matching-covered support.
            perms = []
            for _ in range(3):
                perm = list(range(size))
                rng.shuffle(perm)
                perms.append(perm)
            edges = sorted({(i, size + perm[i]) for i in range(size) for perm in perms})
            basis = cycle_basis(n, edges)
            normal = [sum(((row >> e) & 1) << j for j, row in enumerate(basis))
                      for e in range(len(edges))]
            left = [tuple(e for e, uv in enumerate(edges) if uv[0] == i) for i in range(size)]
            stars = [s for s in left if len(s) == 3]
            probes = [rng.randrange(1 << len(basis)) for _ in range(2)]
            for mask in range(1, 1 << len(stars)):
                chosen = list(indices(mask))
                cols = [normal[e] for i in chosen for e in stars[i]]
                assert rank(cols) >= len(chosen) + 1
                reduced = rank(cols + probes) - rank(probes)
                assert reduced >= len(chosen) - 1
                families += 1
            ref = sum(1 << edges.index((i, size + perms[0][i])) for i in range(size))
            expected = set(matchings(n, edges)((1 << n) - 1))
            found = set()
            for code in range(1 << len(basis)):
                word = ref
                for j in indices(code):
                    word ^= basis[j]
                if all(any(not word >> e & 1 for e in star) for star in stars):
                    found.add(word)
            assert found == expected
            count += 1
    return count, families


def check_strict_circulants():
    families = 0
    for n in range(4, 12):
        edges = [(i, n + j % n) for i in range(n) for j in (i - 1, i, i + 1)]
        edge = {uv: 1 << j for j, uv in enumerate(edges)}
        ref = sum(edge[i, n + i] for i in range(n))
        change = []
        for i in range(n):
            j = (i + 1) % n
            change.append(edge[i, n + i] ^ edge[j, n + j] ^ edge[i, n + j] ^ edge[j, n + i])
        rotation = ref ^ sum(edge[i, n + (i + 1) % n] for i in range(n))
        basis = change + [rotation]
        low = sum(1 << i for i in range(n - (n % 2)))
        high = 1 << n
        words = set(matchings(2 * n, edges)((1 << (2 * n)) - 1))
        signatures = set()
        for code in range(1 << len(basis)):
            w = ref
            for i in indices(code):
                w ^= basis[i]
            if w in words:
                signatures.add(((low & code).bit_count() % 2, (high & code).bit_count() % 2))
        assert signatures == {(0, 0), (1, 0), (0, 1)}
        cols = [sum(((row >> e) & 1) << j for j, row in enumerate(basis))
                for e in range(len(edges))]
        for mask in range(1, 1 << n):
            js = list(indices(mask))
            r = rank([low, high] + [cols[e] for j in js for e in range(3*j, 3*j + 3)]) - 2
            if len(js) == n:
                assert r == n - 1
            elif len(js) == 1:
                assert r == 2
            else:
                assert r >= len(js)
            families += 1
    return families


if __name__ == "__main__":
    rng = Random(71598)
    print("polynomial queries and nonzero derivative branches", check_flips(rng))
    print("cographic reductions and cycle-space evaluations", check_cubic(rng))
    print("local matching shortcut checks", check_shortcuts())
    print("color-coded quadratic moment comparisons", check_moment_dp(rng))
    print("bipartite graphs and subfamily slack checks", check_bipartite_slack(rng))
    print("strict circulant core subfamily checks", check_strict_circulants())
