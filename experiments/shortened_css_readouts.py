"""Check the virtual CSS ports and splitting of affine isotropic graph fibers on tiny graphs."""
from functools import lru_cache
from itertools import combinations, permutations
from random import Random

from binary_matroid_three_pins import find_pair, linear, rank, span
from css_regular_recognition import recover, transform


GL2 = tuple((0,) + p for p in permutations((1, 2, 3)))


def parity(w):
    return w.bit_count() % 2


def basis(words):
    result = []
    space = {0}
    for w in sorted(words):
        if w not in space:
            result.append(w)
            space |= {s ^ w for s in space}
    return result


def perp(words, m):
    return [y for y in range(1 << m) if all(not parity(x & y) for x in words)]


def parts(w, m):
    return w & ((1 << m)-1), w >> m


def change(w, maps, affine=False):
    m = len(maps)
    x, y = transform(*parts(w, m), maps, affine)
    return x | (y << m)


def state(w, i, m):
    return ((w >> i) & 1) | (((w >> (m + i)) & 1) << 1)


@lru_cache(maxsize=None)
def subspaces(s):
    found = {frozenset({0})}
    layer = found
    while layer:
        new = set()
        for sub in layer:
            for v in range(1, 1 << s):
                if v not in sub:
                    new.add(frozenset(sub | {w ^ v for w in sub}))
        layer = new - found
        found |= new
    return sorted(found, key=lambda h: (len(h), sorted(h)))


def css_chart(dirs, m):
    # Enumerate coefficient subspaces instead of assuming a CSS stabilizer oracle.
    r = len(dirs)
    lines = []
    for h in subspaces(r):
        states = [{state(linear(dirs, w), i, m) for w in h} - {0} for i in range(m)]
        if all(len(a) <= 1 for a in states):
            lines.append((h, [next(iter(a), 0) for a in states]))
    for h, a in lines:
        for k, b in lines:
            if len(k)*len(h) != 1 << r or len(k & h) != 1:
                continue
            if any(x and x == y for x, y in zip(a, b)):
                continue
            return [next(g for g in GL2 if g[x] in (0, 1) and g[y] in (0, 2))
                    for x, y in zip(a, b)]
    return None


def auxiliary_witness(origin, dirs, maps):
    m = len(maps)
    a, b = parts(change(origin, maps, True), m)
    image = [parts(change(w, maps), m) for w in dirs]
    u, v = basis(x for x, y in image), basis(y for x, y in image)
    assert len(u) + len(v) == len(dirs)
    assert not parity(a & b)
    rem = []
    for w in perp(v, m):
        if w not in span(u + rem):
            rem.append(w)
    e = len(rem)
    assert e <= 3
    for change_basis in permutations(range(1, 1 << e), e):
        if rank(change_basis) != e:
            continue
        columns = [linear(rem, w) for w in change_basis]
        s = next(j for j in range(1 << e) if (linear(columns, j) ^ a) in span(u))
        t = sum(parity(w & b) << i for i, w in enumerate(columns))
        if not (s & t):
            break
    else:
        raise AssertionError("orthogonal virtual coordinates must admit disjoint bases")
    cycle_base = [w << 3 for w in u] + [(w << 3) | (1 << i) for i, w in enumerate(columns)]
    cycle_base += [1 << i for i in range(e, 3)]  # zero matrix columns on spare ports
    check = basis(perp(cycle_base, m + 3))
    matrix = [sum(((w >> i) & 1) << j for j, w in enumerate(check)) for i in range(m + 3)]
    pair = find_pair(matrix, s, t)
    if pair is None:
        return None
    x, y = (w >> 3 for w in pair)
    inverse = [tuple(g.index(i) for i in range(4)) for g in maps]
    word = change(x | (y << m), inverse, True)
    assert word ^ origin in span(dirs)
    x, y = parts(word, m)
    assert not x & y
    return word


def graph_word(rows, x):
    return x | (linear(rows, x) << len(rows))


def legal(w, m):
    x, y = parts(w, m)
    return not (x & y)


def proj(w, sites, m):
    x, y = parts(w, m)
    a = sum(((x >> i) & 1) << j for j, i in enumerate(sites))
    b = sum(((y >> i) & 1) << j for j, i in enumerate(sites))
    return a | (b << len(sites))


def factors(dirs, m):
    # Independent small-instance reference: all zero-connectivity site cuts.
    indices = tuple(range(m))
    cuts = []
    for side in range(1 << m):
        a = [i for i in indices if side >> i & 1]
        b = [i for i in indices if not side >> i & 1]
        if rank(proj(w, a, m) for w in dirs) + rank(proj(w, b, m) for w in dirs) == len(dirs):
            cuts.append(side)
    signatures = [tuple((side >> i) & 1 for side in cuts) for i in indices]
    return [[i for i in indices if signatures[i] == k] for k in dict.fromkeys(signatures)]


def q(w, m):
    x, y = parts(w, m)
    return parity(x & y)


def symp(w, t, m):
    return q(w ^ t, m) ^ q(w, m) ^ q(t, m)


def check_factors(origin, dirs, m):
    groups = factors(dirs, m)
    feasible = True
    deficits = []
    for g in groups:
        k = len(g)
        a = proj(origin, g, m)
        d = basis(proj(w, g, m) for w in dirs)
        sub = span(d)
        deficits.append(k - len(d))
        assert k >= len(d)
        assert {q(a ^ w, k) for w in sub} == {q(a, k)}
        if q(a, k):
            feasible = False
            continue
        # Reference check of the extension lemma: greedily search one singular
        # orthogonal direction at a time, then exhaust the broad completed coset.
        full = set(sub)
        while len(full) < 1 << k:
            h = next(w for w in range(1, 1 << (2*k)) if w not in full and
                     q(a ^ w, k) == 0 and all(not symp(w, t, k) for t in full))
            full |= {w ^ h for w in full}
        assert all(q(a ^ w, k) == 0 for w in full)
        feasible &= any(legal(a ^ w, k) for w in sub)
    assert sum(deficits) == m - len(dirs)
    assert feasible == any(legal(origin ^ w, m) for w in span(dirs))
    return len(groups) > 1, max(deficits, default=0) <= 2


def dense_tests():
    rng = Random(316822)
    fibers = admitted = yes = split = small = 0
    for n in (4, 5, 6):
        for _ in range(9):
            rows = [0]*n
            for i, j in combinations(range(n), 2):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            r = rng.choice((2, 3, 3))
            P = []
            while len(P) < r:
                w = rng.randrange(1 << n)
                if w not in span(P):
                    P.append(w)
            f = lambda x: sum(parity(x & p) << i for i, p in enumerate(P))
            dirs = basis(graph_word(rows, x) for x in range(1 << n) if not f(x))
            maps = css_chart(dirs, n)
            for d in range(1 << r):
                actual = [graph_word(rows, x) for x in range(1 << n) if f(x) == d]
                origin = actual[0]
                s, b = check_factors(origin, dirs, n)
                split += s
                small += b
                fibers += 1
                if maps is None:
                    continue
                w = auxiliary_witness(origin, dirs, maps)
                assert (w is not None) == any(legal(x, n) for x in actual)
                if w is not None:
                    assert w in actual
                    yes += 1
                admitted += 1
    return fibers, admitted, yes, split, small


def strict_example():
    rows = [146, 5, 10, 20, 41, 80, 160, 65]
    n = len(rows)
    terms = [0, 1, 4]
    helpers = [i for i in range(n) if i not in terms]
    graph = [graph_word(rows, x) for x in range(1 << n)]
    actual = [w for w in graph if all(state(w, i, n) == 1 for i in terms)]
    assert [parts(w, n)[0] for w in actual if legal(w, n)] == [31, 95]
    assert recover(rows) is None
    for side in range(1 << n):
        if 2 <= side.bit_count() <= n-2:
            assert rank(rows[i] & ~side for i in range(n) if side >> i & 1) >= 2
    projected = [proj(w, helpers, n) for w in actual]
    a = projected[0]
    dirs = basis(w ^ a for w in projected)
    assert len(helpers) - len(dirs) == 3
    maps = css_chart(dirs, len(helpers))
    assert maps is not None
    word = auxiliary_witness(a, dirs, maps)
    assert word in projected and legal(actual[projected.index(word)], n)
    return parts(actual[projected.index(word)], n)[0]


def split_prime_noncss():
    rows = [42, 49, 56, 21, 14, 7]
    probes = [39, 7, 43]
    n = len(rows)
    assert recover(rows) is None
    for side in range(1 << n):
        if 2 <= side.bit_count() <= n-2:
            assert rank(rows[i] & ~side for i in range(n) if side >> i & 1) >= 2
    dirs = basis(graph_word(rows, x) for x in perp(probes, n))
    assert css_chart(dirs, n) is None
    groups = factors(dirs, n)
    assert groups == [[0, 1, 2, 3, 4], [5]]
    assert [len(g)-rank(proj(w, g, n) for w in dirs) for g in groups] == [2, 1]
    counts = []
    for d in range(8):
        actual = [graph_word(rows, x) for x in range(1 << n)
                  if sum(parity(x & p) << i for i, p in enumerate(probes)) == d]
        assert check_factors(actual[0], dirs, n) == (True, True)
        counts.append(sum(legal(w, n) for w in actual))
    assert counts == [2, 2, 0, 2, 4, 4, 0, 4]
    return counts


def site_tests():
    rng = Random(46258)
    hit = [0, 0, 0, 0]
    totals = 0
    for n in range(3, 7):
        for _ in range(35):
            rows = [0]*n
            for i, j in combinations(range(n), 2):
                if rng.randrange(2):
                    rows[i] |= 1 << j
                    rows[j] |= 1 << i
            # Include translated local frames to test all three forbidden positions.
            frame = [rng.choice(GL2) for i in range(n)]
            restrict = [rng.randrange(1 << n) for i in range(min(3, n-1))]
            seed = rng.randrange(1 << n)
            space = [change(graph_word(rows, x ^ seed), frame, True) for x in perp(restrict, n)]
            for i in range(n):
                local = {state(w, i, n) for w in space}
                if len(local) > 2:
                    continue
                cut = [j for j in range(n) if j != i]
                old_defect = n - (len(space).bit_length()-1)
                cut_space = [w for w in space if state(w, i, n) != 3]
                if len(local) == 1:
                    hit[0 if cut_space else 1] += 1
                else:
                    hit[2 if 3 in local else 3] += 1
                if not cut_space:
                    assert all(not legal(w, n) for w in space)
                    continue
                lifted = {proj(w, cut, n): w for w in cut_space}
                new_defect = n - 1 - (len(lifted).bit_length()-1)
                assert new_defect <= old_defect
                assert all(not q(w, n-1) for w in lifted)
                assert {proj(w, cut, n) for w in space if legal(w, n)} == {
                    w for w in lifted if legal(w, n-1)}
                assert all(legal(lifted[w], n) for w in lifted if legal(w, n-1))
                totals += 1
    assert all(hit)
    return hit, totals


if __name__ == '__main__':
    print('dense fibers, CSS-admitted, reconstructed, split, all defects at most two', dense_tests())
    print('strict split-prime example, reconstructed selector', strict_example())
    print('split-prime non-CSS host and fiber, all eight populations', split_prime_noncss())
    print('forced legal, forced forbidden, forced line, free line; recovered projections', site_tests())
