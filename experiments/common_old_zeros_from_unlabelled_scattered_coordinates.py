"""Verify two supplied old words using shared physical positions only.

Each pad input is an unordered collection of unordered sets of physical
column numbers. The public set of pad evaluation points has no pairing
with these sets. All non-pad sites can share a single unknown permutation.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, permutations

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units
from old_demand_zeros_from_a_reservoir_without_order import seed_labels
from old_zero_sets_from_full_block_images_of_demand_evaluations import reduction
from recovering_evaluation_positions_from_unordered_demand_pads import (
    anchor_rank, puncture, shorten)
from restoring_graph_blocks_from_numbered_pad_measurements import (
    circuit, express, pad_chart, plus, private_rows, signals, triangles)


def pad_orders(q, d, m, ell, s, K, public, sets, V):
    """Two shortening passes on the pads alone, without using off-pad boundaries."""
    labels = seed_labels(q, public)
    t = len(sets)
    a = K-3
    if a < 0 or t < len(labels)+2*a or s+ell <= m-s:
        raise ValueError("insufficient pads or alphabet")
    rows = tuple(Layer(q, d, units(s), 3).polynomial_rows())
    cols = tuple(i for sites in sets for i in sites)
    H = basis(q, (tuple(v[i] for i in cols) for v in V), len(cols))
    rest = sorted(set(public)-set(labels))

    def trial(seed):
        known = dict(zip(labels, seed))
        left = [j for j in range(t) if j not in seed]

        def step(hidden, work):
            space = shorten(q, H, m, t, hidden)
            for i in work:
                local = puncture(q, space, m, seed+(i,))
                choices = [j for j in rest if
                           anchor_rank(q, m, s, rows, labels+(j,), local) >= s+ell]
                if len(choices) != 1 or choices[0] in known:
                    return False
                known[choices[0]] = i
            return True

        if step(left[:a], left[a:]) and step(left[a:a+a], left[:a]):
            return {j: sets[known[j]] for j in public}
        return None

    for attempt, seed in enumerate(permutations(range(t), len(labels)), 1):
        pads = trial(seed)
        if pads is not None:
            yield attempt, pads


def polynomial_at(E, coeff, point):
    s = E.size
    result = coeff[-s:]
    if point is not None:
        for i in reversed(range(len(coeff)//s-1)):
            result = plus(E.q, E.mul(result, point), coeff[i*s:(i+1)*s])
    return result


def splitter(q, s, count):
    """Split a dual message supported on at most three projective evaluations."""
    b, r = divmod(count, s)
    if b < 6:
        raise ValueError("six complete coefficients needed")
    e = units(s)
    E = Layer(q, 1, e, 1)
    table = [[E.mul(a, u) for u in e] for a in e]

    def roots(v):
        # p has homogeneous degree three. Test v on every p X^j a
        # in the homogeneous complete part of degree b-1.
        A = basis(q, (tuple(dot(v[(j+i)*s:(j+i+1)*s], c) % q
                            for i in range(4) for c in line)
                      for j in range(b-3) for line in table), 4*s)
        if not A:
            raise ValueError("no annihilating cubic")
        for z in range(q**s):
            x = E.vector(z)
            if all(not any(polynomial_at(E, p, x)) for p in A):
                yield x
        if not r and all(not any(p[-s:]) for p in A):
            yield None

    @lru_cache(maxsize=None)
    def block(x):
        if x is None:
            return tuple((0,)*(count-s)+y for y in e)
        power = E.vector(1)
        cols = []
        while len(cols) < count:
            cols.extend(E.mul(power, a) for a in e)
            power = E.mul(power, x)
        return tuple(zip(*cols[:count]))

    def split(v):
        if not any(v):
            return {}
        points = tuple(roots(v))
        if not 1 <= len(points) <= 3:
            raise ValueError("invalid number of roots")
        rows = tuple(w for x in points for w in block(x))
        pivots = reduction(q, [w+u for w, u in zip(rows, units(len(rows)))], count)
        weights = express(q, pivots, v)
        if weights is None or len(pivots) != len(rows):
            raise ValueError("nonunique projective support")
        return {x: tuple(dot(weights[j*s:(j+1)*s], col) % q for col in zip(*block(x)))
                for j, x in enumerate(points)}
    return split


def intersection(first, second):
    # In each layer separately the other sites of the two relations
    # are disjoint. An invisible contribution has empty intersection.
    common = first.keys() & second.keys()
    if not common:
        return None
    point, = common
    if first[point] != second[point]:
        raise ValueError("incompatible decompositions")
    return first[point]


@dataclass(frozen=True)
class ScatteredReading:
    q: int
    H: tuple
    pads: dict
    attempts: int
    coords: tuple
    chart: tuple
    p: tuple
    terms: dict
    free: tuple

    def read(self, word):
        if any(dot(h, word) % self.q for h in self.H):
            raise ValueError("word outside the received kernel")
        x = tuple(word[i] for i in self.coords)
        y = express(self.q, self.chart, tuple(word[j] for j in self.p))

        def value(entry):
            f, g = entry
            return (dot(x, f)-dot(y, g)) % self.q
        return value(self.free), {C: value(t) for C, t in self.terms.items()}


def scalar_part(rows, m, low, high, b, top, q):
    """Componentwise majority removes the need to pair the padding at all."""
    if len(rows) < 2*m+1:
        raise ValueError("too few repeated scalar witnesses")
    t = rows[0]
    samples = [plus(q, t.value, w.value, -1) for w in rows[:2*m+1]]

    def locate(parts, size):
        zero = (0,)*size
        seen = []
        for pos in set().union(*(a.keys() for a in parts)):
            x, votes = Counter(a.get(pos, zero) for a in parts).most_common(1)[0]
            if votes <= m:
                raise ValueError("no strict majority")
            if x != zero:
                seen.append(x)
        if len(seen) > 1:
            raise ValueError("scalar tagged at multiple sites")
        return seen[0] if seen else zero

    return (t.raw, locate([low(x[:b]) for x in samples], b)
            + locate([high(x[b:]) for x in samples], top))


def read_arm(q, H, d, m, ell, s1, k, public, sets, opposite=None):
    """Build a reader using unnamed pad sets. No off-pad permutation is input."""
    H = tuple(map(tuple, H))
    V = basis(q, H, d*m)
    sets = tuple(sorted(tuple(sorted(g)) for g in sets))
    public = tuple(sorted(public))
    if len(sets) != len(public):
        raise ValueError("missing pads")
    cols = {i for g in sets for i in g}
    coords = tuple(i for i in range(d*m) if i not in cols)
    cut = basis(q, (tuple(h[j] for j in coords) for h in H), len(coords))
    L = private_rows(q, cut, m)
    if len(L) != ell*(d-len(sets)):
        raise ValueError("unexpected private rank")
    b = s1*k
    top = len(V)-len(cut)-len(sets)*ell-b
    s2 = m-ell-s1
    K = top//s2

    for attempts, pads in pad_orders(q, d, m, ell, s2, K, public, sets, V):
        try:
            p, chart, lift, _, _ = pad_chart(q, d, m, ell, s1, k, pads, V)
        except ValueError:
            continue
        break
    else:
        raise ValueError("no full pad chart")

    tags = signals(q, L, cut, [tuple(r[i] for i in coords) for r in lift])
    groups = defaultdict(list)
    support = {}
    for f in tags:
        if any(f.name):
            groups[f.name].append(f)
            support[f] = frozenset(coords[i] for i, x in enumerate(f.raw) if x)
    repeated, = [name for name in groups if len(groups[name]) > m]
    scalar = groups.pop(repeated)

    low = splitter(q, s1, b)
    high = splitter(q, s2, top)

    def recover(f, x, y):
        lo = intersection(low(x[:b]), low(y[:b])) or (0,)*b
        hi = intersection(high(x[b:]), high(y[b:])) or (0,)*top
        return f.raw, lo+hi

    if opposite is None:
        free = scalar_part(scalar, m, low, high, b, top, q)
    else:
        # Optional shortcut if the other arm also names the same pad blocks.
        t, v, w = (next(f for f in scalar if support[f] <= set(g))
                   for g in tuple(opposite)[:3])
        free = recover(t, plus(q, t.value, v.value, -1), plus(q, t.value, w.value, -1))
    terms = {}
    for name, rows in groups.items():
        f = rows[0]
        choices = list(triangles(q, name, groups))
        pair = next((u, z) for u, z in combinations(choices, 2)
                    if set(u[:2]).isdisjoint(z[:2]))

        def relation(c):
            a, b1, g, h = c
            return circuit(q, f, groups[a][0], groups[b1][0], g, h)

        C = frozenset().union(*(support[g] for g in rows))
        terms[C] = recover(f, *map(relation, pair))
    return ScatteredReading(q, H, pads, attempts, coords, chart, p, terms, free)


def physical_signatures(q, H, n, m, ell, zero_union, opposite_union=None):
    """Find active graph supports from the arm's own union of pad columns."""
    coords = tuple(i for i in range(n) if i not in zero_union)
    cut = basis(q, (tuple(h[j] for j in coords) for h in H), len(coords))
    L = private_rows(q, cut, m)
    if len(L)*m != ell*len(coords):
        raise ValueError("unexpected local rank")
    groups = defaultdict(set)
    for t in signals(q, L, cut, ()):
        if any(t.name):
            groups[t.name].update(coords[i] for i, a in enumerate(t.raw) if a)
    pad, = [C for C in groups.values() if len(C) > m]
    if opposite_union is not None and pad.isdisjoint(opposite_union):
        raise ValueError("inconsistent pad unions")
    return tuple(frozenset(C) for C in groups.values() if C is not pad)


def match_supports(left, right):
    pairs = {u: tuple(v for v in right if not u.isdisjoint(v)) for u in left}
    if any(len(v) != 1 for v in pairs.values()):
        raise ValueError("ambiguous physical matching")
    out = {u: vs[0] for u, vs in pairs.items()}
    if len(set(out.values())) != len(out) or set(out.values()) != set(right):
        raise ValueError("no bijection")
    return out


def align(three, five):
    """Alignment on the original physical supports. No evaluation names used."""
    return match_supports(three.terms, five.terms)


def covers(three, five, x, y):
    a, left = three.read(x)
    b, right = five.read(y)
    return bool(a and b and all(left[u] or right[v] for u, v in align(three, five).items()))
