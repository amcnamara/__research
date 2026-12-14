"""Read old symbols from scattered off-pad coordinates in the generated family.

The public input names only the zero pads at a prime. Pad values map each
public pad index to its list of physical column numbers, in any order.
Off-pad coordinates may undergo an arbitrary signed permutation.
"""
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, islice

from joint_cover_on_reindexed_demand_checks import basis
from linear_support_by_two_recovered_evaluation_spaces import Layer, dot, units
from old_zero_sets_from_full_block_images_of_demand_evaluations import reduction, span


def plus(q, x, y, a=1):
    return tuple((u+a*v) % q for u, v in zip(x, y, strict=True))


def express(q, pivots, vector):
    """Reduction on rows with attached coordinates, or None outside the space."""
    n = len(vector)
    x = tuple(vector)+(0,)*(len(pivots[0][1])-n)
    for p, row in pivots:
        if x[p] % q:
            x = plus(q, x, row, -x[p])
    if any(x[:n]):
        return None
    return tuple(-v % q for v in x[n:])


def chart_layer(q, d, m, s, count, pad_ids, H, local):
    """Obtain all pad lifts for one section from pad checks alone."""
    layer = Layer(q, d, units(s), (count+s-1)//s)
    rows = tuple(islice(layer.polynomial_rows(), count))
    width = m*len(pad_ids)
    constraints = (tuple(h[i]*x for i in range(width)
                         for x in row[pad_ids[i//m]]) for h in H for row in rows)
    maps = basis(q, constraints, width*s)
    # Work modulo each pad's independent local space. A nonzero map
    # there supplies every row, up to a common field multiplier.
    local_checks = basis(q, local, width)
    for f in maps:
        matrix = [f[i*s:(i+1)*s] for i in range(width)]
        out = tuple(tuple(dot(r, row[pad_ids[i//m]]) % q
                          for i, r in enumerate(matrix)) for row in rows)
        if any(dot(h, out[0]) % q for h in local_checks):
            return out, rows
    raise ValueError("missing pad chart")


def pad_chart(q, d, m, ell, s1, k, pads, V):
    ids = tuple(pads)
    p = tuple(i for j in ids for i in pads[j])
    if (len(set(p)) != len(p) or any(len(v) != m for v in pads.values())
            or not set(ids) <= set(range(d)) or not set(p) <= set(range(m*d))):
        raise ValueError("invalid named pads")
    width = len(p)
    short = tuple(tuple(v[i] for i in p) for v in V)
    H = basis(q, short, width)
    local = []
    for j in range(0, width, m):
        rows = basis(q, (h[j:j+m] for h in H), m)
        if len(rows) != ell:
            raise ValueError("pad private dimension")
        local.extend((0,)*j+r+(0,)*(width-j-m) for r in rows)
    s2 = m-s1-ell
    top = width-len(H)-len(local)-s1*k
    if top < 3*s2 or k < 3 or s2 < 2:
        raise ValueError("too few degrees")
    A, lo = chart_layer(q, d, m, s1, s1*k, ids, H, local)
    B, hi = chart_layer(q, d, m, s2, top, ids, H, local)
    generators = A+B
    chart = reduction(q, [r+y for r, y in zip(generators, units(len(generators)))]
                      + [r+(0,)*len(generators) for r in local], width)
    # Lift each message basis vector to an arbitrary full received word.
    ext = {}
    for v, r in zip(V, short):
        x = r+v
        for j in range(width):
            if x[j]:
                if j in ext:
                    x = plus(q, x, ext[j], -x[j])
                else:
                    a = pow(x[j], -1, q)
                    ext[j] = tuple(a*u % q for u in x)
                    break
    lift = tuple(express(q, sorted(ext.items()), w) for w in generators)
    if any(w is None for w in lift) or len(chart) != len(ext):
        raise ValueError("incomplete chart")
    off = tuple(i for i in range(d) if i not in pads)
    effects = {i: tuple(tuple(col)+(0,)*top for col in zip(*(r[i] for r in lo))) +
                     tuple((0,)*len(lo)+tuple(col) for col in zip(*(r[i] for r in hi)))
               for i in off}
    return p, chart, lift, effects, min(k, top//s2)


def private_rows(q, W, m):
    """The nullspace implementation uses a systematic basis over its free columns."""
    width = len(W[0])

    def candidates():
        rows = [(w, sum(map(bool, w))) for w in W]
        for w, weight in rows:
            if weight <= m:
                yield w
        for (x, wx), (y, wy) in combinations(rows, 2):
            # Two short rows are already in the span. A difference of
            # weights is a lower bound for every two-row combination.
            if max(wx, wy) <= m or abs(wx-wy) > m:
                continue
            for a in range(1, q):
                w = plus(q, x, y, a)
                if sum(map(bool, w)) <= m:
                    yield w

    return span(q, candidates(), width)


@dataclass(frozen=True)
class Signal:
    name: tuple
    value: tuple
    raw: tuple


def signals(q, L, W, lifts):
    ans = []
    for t in basis(q, L, len(W[0])):
        supp = [(i, a) for i, a in enumerate(t) if a]
        code = tuple(sum(r[i]*a for i, a in supp) % q for r in W)
        factor = pow(next((x for x in code if x), 1), -1, q)
        raw = tuple(x*factor % q for x in t)
        ans.append(Signal(tuple(x*factor % q for x in code),
                          tuple(dot(r, raw) % q for r in lifts), raw))
    return ans


def triangles(q, x, names):
    # x + a y + b z = 0, all three projective directions different.
    for y in names:
        if x == y or not any(y):
            continue
        for a in range(1, q):
            z = plus(q, x, y, a)
            b = next(v for v in z if v)
            target = tuple(v*pow(b, -1, q) % q for v in z)
            if target in names and y < target:
                yield y, target, a, -b % q


def circuit(q, x, y, z, a, b):
    return plus(q, plus(q, x.value, y.value, a), z.value, b)

@dataclass(frozen=True)
class Recovered:
    q: int
    named: tuple
    off_coords: tuple
    pads: tuple
    chart: tuple
    terms: tuple
    private_dimension: int
    old_dimension: int
    methods: tuple
    H: tuple

    def project(self, supplied):
        if any(dot(h, supplied) % self.q for h in self.H):
            raise ValueError("not a received kernel vector")
        theta = express(self.q, self.chart, tuple(supplied[i] for i in self.pads))
        x = tuple(supplied[j] for j in self.off_coords)
        return tuple(0 if t is None else
                     (dot(t[0], x)-dot(t[1], theta)) % self.q for t in self.terms)


def recover(q, checks, d, m, ell, s1, k, pads, *, triple_first=False):
    H = tuple(map(tuple, checks))
    n = m*d
    V = basis(q, H, n)
    p, chart, lift, effects, depth = pad_chart(q, d, m, ell, s1, k, pads, V)
    off = tuple(effects)
    mask = set(p)
    coords = tuple(i for i in range(n) if i not in mask)
    W = basis(q, (tuple(r[i] for i in coords) for r in H), len(coords))
    L = private_rows(q, W, m)
    if len(L) != ell*len(off):
        raise ValueError("unexpected short subspace")
    tags = signals(q, L, W, [tuple(r[i] for i in coords) for r in lift])
    names = defaultdict(list)
    for j, t in enumerate(tags):
        names[t.name].append(j)
    width = len(tags[0].value)
    s = m-ell

    @lru_cache(maxsize=None)
    def dual(sites):
        return basis(q, (r for i in sites for r in effects[i]), width)

    def unique_support(word, size):
        # For a singleton candidate and a true pair, depth three is
        # enough. Use the wider search only when twice the size fits.
        maximum = min(size, depth//2)
        for a in range(1, maximum+1):
            for sites in combinations(off, a):
                if all(dot(h, word) % q == 0 for h in dual(sites)):
                    return set(sites)
        return set(off)

    def locate(j):
        t = tags[j]
        if not any(t.name):
            return unique_support(t.value, 1), "single"

        possible = set(off)
        if depth >= 6 and triple_first:
            for y, z, a, b in triangles(q, t.name, names):
                v = circuit(q, t, tags[names[y][0]], tags[names[z][0]], a, b)
                possible &= unique_support(v, 3)
                if len(possible) == 1:
                    return possible, "triangle"
        for h in names[t.name]:
            if h != j:
                possible &= unique_support(plus(q, t.value, tags[h].value, -1), 2)
                if len(possible) == 1:
                    return possible, "pair"
        if depth >= 6 and not triple_first:
            for y, z, a, b in triangles(q, t.name, names):
                v = circuit(q, t, tags[names[y][0]], tags[names[z][0]], a, b)
                possible &= unique_support(v, 3)
                if len(possible) == 1:
                    return possible, "triangle"
        raise ValueError("position unresolved")

    bucket = {i: [] for i in off}
    methods = []
    for j in range(len(tags)):
        sites, how = locate(j)
        if len(sites) != 1:
            raise ValueError("ambiguous signal")
        bucket[next(iter(sites))].append(j)
        methods.append(how)

    # Some unobserved coordinates are pure private units. They have no
    # owner in the dual and may be assigned arbitrarily to fill the slots.
    occupied = set(p)
    blocks = {i: list(pads[i]) for i in pads}
    labels = {}
    for i in off:
        js = bucket[i]
        if len(js) != s:
            raise ValueError("incorrect number of quotient directions")
        taken = {coords[a] for j in js for a, x in enumerate(tags[j].raw) if x}
        if occupied & taken or len(taken) > m:
            raise ValueError("overlapping blocks")
        blocks[i] = sorted(taken)
        occupied |= taken
        active = next((tags[j] for j in js if any(tags[j].name)), None)
        # A zero pad outside the named list has no old component.
        if active is not None:
            labels[i] = active
    remaining = iter(sorted(set(range(n))-occupied))
    for i in off:
        blocks[i].extend(islice(remaining, m-len(blocks[i])))

    # The old symbol now has a known relation with distinct sites.
    # Decompose its old-free combined value on exactly this support.
    owners = {}
    for i, t in labels.items():
        owners[t.name] = i
    terms = [None]*d
    for i, t in labels.items():
        peer = next((j for j, r in labels.items() if i != j and r.name == t.name), None)
        if peer is not None:
            sites = i, peer
            value = plus(q, t.value, labels[peer].value, -1)
        else:
            y, z, a, b = next(triangles(q, t.name, owners))
            sites = i, owners[y], owners[z]
            value = circuit(q, t, labels[sites[1]], labels[sites[2]], a, b)
        rows = [r for site in sites for r in effects[site]]
        pivots = reduction(q, [r+e for r, e in zip(rows, units(len(rows)))], width)
        weights = express(q, pivots, value)
        if weights is None:
            raise ValueError("missing joint support")
        first = tuple(dot(col, weights[:s]) % q for col in zip(*effects[i]))
        terms[i] = t.raw, first

    return Recovered(q, tuple(tuple(blocks[j]) for j in range(d)), coords, p,
                     chart, tuple(terms), len(L), len(W)-len(L), tuple(methods), H)
