"""Small exact controls for convex star recovery, matching lifts and double arcs."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from random import Random


def sign(mask, word):
    return (-1)**((mask & word).bit_count())


def spectrum(values):
    return [Q(sum(v * sign(s, x) for x, v in enumerate(values)), len(values))
            for s in range(len(values))]


def possible_stars(neighbors):
    edges = list(range(len(neighbors)))
    e = edges[0]
    f = min(neighbors[e])
    common = neighbors[e] & neighbors[f]
    out = set()
    for exception in [None, *common]:
        first = frozenset({e, f} | (common - {exception}))
        known = set()
        pending = [first]
        ok = True
        while pending and ok:
            star = pending.pop()
            if star in known:
                continue
            known.add(star)
            for i in star:
                if not star - {i} <= neighbors[i]:
                    ok = False
                    break
                other = frozenset({i} | (neighbors[i] - star))
                if other not in known:
                    pending.append(other)
        if ok and all(sum(i in s for s in known) == 2 for i in edges):
            out.add(frozenset(known))
    return out


def project(values, stars):
    a = spectrum(values)
    count = len(values).bit_length() - 1
    recovered = [a[0] + sum(a[1 << e] * sign(1 << e, x) for e in range(count))
                 for x in range(len(values))]
    for star in stars:
        ids = sorted(star)
        d = len(ids)
        anchor = ids[0]
        eta = {anchor: 1}
        for j in ids[1:]:
            eta[j] = 1 if a[(1 << anchor) | (1 << j)] > 0 else -1
        profile = [Q(0)] * (d+1)
        for k in range(2, d+1):
            coef = sum(a[sum(1 << e for e in sub)] * prod(eta[e] for e in sub)
                       for sub in combinations(ids, k)) / comb(d, k)
            for j in range(d+1):
                profile[j] += coef * sum((-1)**b * comb(j, b)*comb(d-j, k-b)
                                         for b in range(k+1) if b <= j and k-b <= d-j)
        if any(profile[j+2]+profile[j] < 2*profile[j+1] for j in range(d-1)):
            return False
        for x in range(len(values)):
            j = sum(eta[e] * sign(1 << e, x) < 0 for e in ids)
            recovered[x] += profile[j]
    return recovered == values


def matching_min(edges, signs, profiles, costs):
    # Explicit token and slot edges. Recursion requires every token to be covered.
    adjacency = {}
    n_tokens = sum(2 if signs[i][0] == signs[i][1] else 1
                   for i in range(len(edges)))
    slot_numbers = []
    next_slot = n_tokens
    for f in profiles:
        slot_numbers.append(list(range(next_slot, next_slot + len(f)-1)))
        next_slot += len(f)-1
    tok = offset = 0
    for e, (u, v) in enumerate(edges):
        a, b = signs[e]
        same = a == b
        if same:
            # Taking slots means local bit y=1, x=y if a>0 and x=1-y otherwise.
            adjustment = costs[e] if a > 0 else -costs[e]
            offset += costs[e] if a < 0 else 0
            adjacency[tok] = [(tok+1, 0)]
            adjacency[tok+1] = [(tok, 0)]
            endpoints = ((u, tok, adjustment), (v, tok+1, 0))
        else:
            adjacency[tok] = []
            endpoints = ((u, tok, costs[e] if a > 0 else 0),
                         (v, tok, costs[e] if b > 0 else 0))
        for node, token, fee in endpoints:
            f = profiles[node]
            adjacency[token].extend((s, f[j+1]-f[j]+fee)
                                    for j, s in enumerate(slot_numbers[node]))
        tok += 2 if same else 1

    @lru_cache(None)
    def optimum(used):
        free = ((1 << n_tokens)-1) & ~used
        if not free:
            return 0
        i = (free & -free).bit_length()-1
        return min((w + optimum(used | (1 << i) | (1 << j))
                    for j, w in adjacency[i] if not (used >> j) & 1), default=float('inf'))

    return sum(f[0] for f in profiles) + offset + optimum(0)


def test_convex():
    rng = Random(51)
    tests = 0
    for size, edges in [(4, [(0, 1), (1, 2), (2, 3)]),
                        (4, list(combinations(range(4), 2))),
                        (5, [(0, i) for i in range(1, 5)]),
                        (3, list(combinations(range(3), 2)))]:
        star = [frozenset(i for i, edge in enumerate(edges) if v in edge) for v in range(size)]
        for _ in range(12):
            profiles = []
            for s in star:
                f = [rng.randrange(-3, 4)]
                delta = rng.randrange(-5, 5)
                for j in range(len(s)):
                    delta += rng.randrange(1, 5)
                    f.append(f[-1]+delta)
                profiles.append(f)
            signs = [tuple(rng.choice((-1, 1)) for _ in range(2)) for e in edges]
            costs = [rng.randrange(-5, 6) for _ in edges]
            values = []
            for x in range(1 << len(edges)):
                counts = [0] * size
                for e, edge in enumerate(edges):
                    for endpoint, v in enumerate(edge):
                        counts[v] += signs[e][endpoint] * sign(1 << e, x) < 0
                values.append(sum(f[k] for f, k in zip(profiles, counts)) +
                              sum(costs[e] * ((x >> e) & 1) for e in range(len(edges))))
            a = spectrum(values)
            neighbors = [{j for j in range(len(edges)) if j != i and a[(1 << j) | (1 << i)]}
                         for i in range(len(edges))]
            candidates = possible_stars(neighbors)
            assert frozenset(star) in candidates
            assert any(project(values, parts) for parts in candidates)
            assert matching_min(edges, signs, profiles, costs) == min(values)
            tests += 1
    return tests


def test_center():
    rng = Random(117)
    cases = 0
    for n in range(2, 9):
        for _ in range(12):
            rows = [[rng.randrange(-3, 4) for i in range(n)] for j in range(n+1)]
            weights = [rng.randrange(1, 8) for row in rows]
            matrix = [[sum(w*row[i]*row[j] for row, w in zip(rows, weights))
                       for j in range(n)] for i in range(n)]
            t = Q(1, rng.randrange(3, 7))
            c = t*t*sum(map(sum, matrix))
            l = [matrix[i][i]-2*t*sum(matrix[i]) for i in range(n)]
            for i in range(n):
                offsum = 2 * (sum(matrix[i])-matrix[i][i])
                assert (l[i]+t*offsum)/(1-2*t) == matrix[i][i]
            h1 = c + sum(l) + 2*sum(matrix[i][j] for i in range(n) for j in range(i))
            assert c*(1-t)**2 == h1*t*t
            cases += 1
    return cases


def match_count(n, edges):
    neighbors = [sum(1 << (v if u == i else u) for u, v in edges if i in (u, v))
                 for i in range(n)]

    @lru_cache(None)
    def count(mask):
        if not mask:
            return 1
        i = (mask & -mask).bit_length()-1
        return sum(count(mask ^ (1 << i) ^ (1 << j)) for j in range(n)
                   if (mask & neighbors[i]) >> j & 1)
    return count((1 << n)-1)


def main():
    stars = test_convex()
    centers = test_center()
    edges = []
    for start in (1, 6, 11):
        a, b, c, d, e = range(start, start+5)
        edges += [(a, c), (a, d), (b, c), (b, d), (c, d), (a, e), (b, e), (0, e)]
    assert match_count(16, edges) == 0
    assert match_count(4, list(combinations(range(4), 2))) == 3
    tested = 0
    for length in (2, 3, 4):
        solutions = []
        for word in product((0, 1), repeat=3*length):
            x, u, link = word[:length], word[length:2*length], word[2*length:]
            if all(u[i]+link[i-1] == 2*x[i] for i in range(length)):
                z = tuple(2*x[i]-link[i] for i in range(length))
                if all(v in (0, 1) for v in z):
                    solutions.append((x, u, link, z))
            tested += 1
        assert set(solutions) == {((a,)*length,)*4 for a in (0, 1)}
    print(f"{stars} exact hidden star/projection/matching minima; {centers} Gram completions; "
          f"2 ordinary matching controls; {tested} literal double-arc ring configurations.")


if __name__ == "__main__":
    main()
