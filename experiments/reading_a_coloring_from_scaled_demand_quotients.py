"""Test a supplied pair of independently scaled old quotient words.

One input to read_arm is the OldQuotient.old basis and the corresponding
projected word. The coordinates may have been scrambled separately at each
prime. The only cross-arm information consumed is the actual counterpart
of each left graph label chosen in advance by requested().
"""
from dataclasses import dataclass
from itertools import combinations

from joint_cover_on_reindexed_demand_checks import basis


def norm(q, col):
    lead = next((v % q for v in col if v % q), 0)
    if not lead:
        return (), 0
    inv = pow(lead, -1, q)
    return tuple(v*inv % q for v in col), lead


def add(q, a, b, k):
    return tuple((x+k*y) % q for x, y in zip(a, b))


def ordered(i, j):
    return (i, j) if i < j else (j, i)


@dataclass(frozen=True)
class Arm:
    edges: dict
    universal: tuple
    other: tuple
    values: tuple
    free: int


def read_arm(q, rows, word):
    """Recover an incidence chart and normalized vertex potentials by triangles."""
    d, rem = divmod(len(word), 256)
    if q not in (3, 5) or not rows or rem or d < 66:
        raise ValueError("bad arm dimensions")
    rays = {}
    multiplicities = {}
    labels = {}
    for i, column in enumerate(zip(*rows, word, strict=True)):
        x, scale = norm(q, column[:-1])
        if not scale:
            if column[-1] % q:
                raise ValueError("nonzero at a zero pad")
            continue
        value = column[-1]*pow(scale, -1, q) % q
        if labels.setdefault(x, value) != value:
            raise ValueError("incompatible repeated value")
        rays.setdefault(x, i)
        multiplicities[x] = multiplicities.get(x, 0)+1
    pad = [x for x, c in multiplicities.items() if c > 1]
    if (len(pad) != 1 or len(rays) != d+1 or
            multiplicities[pad[0]] != d*(128 if q == 3 else 127)):
        raise ValueError("bad free scalar multiplicity")
    free = labels[pad[0]]
    n = len(rows)-len(basis(q, rays, len(rows)))
    del rays[pad[0]]
    return chart_from_rays(q, n, rays, labels, free)[0]


def chart_from_rays(q, n, rays, labels, free, required=12):
    """Return the old graph and the scale for each oriented difference.

    The complete reader uses the twelve-clique requirement. A separate
    projection can omit pad copies once it has isolated its graph rays.
    """
    if required < 3 or n < required:
        raise ValueError("missing clique")
    height = len(next(iter(rays)))

    # In a simple graph another ray in a two-edge span completes a triangle.
    cols = {v: x for x, v in rays.items()}
    neighbors = {i: {} for i in cols}
    for i, j in combinations(cols, 2):
        for c in range(1, q):
            x, _ = norm(q, add(q, cols[i], cols[j], c))
            if x in rays:
                if j in neighbors[i]:
                    raise ValueError("ambiguous completion")
                neighbors[i][j] = neighbors[j][i] = rays[x]
    anchors = [i for i in cols if len(neighbors[i]) == 2*(n-2)]
    tri = next(((a, b, neighbors[a][b]) for a, b in combinations(anchors, 2)
                if neighbors[a].get(b) in anchors), None)
    if tri is None:
        raise ValueError("missing universal triangle")
    ab, ac, bc = tri
    spokes = [ab, ac]
    for i, j in neighbors[ab].items():
        if i < j and ac not in (i, j):
            if (i in neighbors[ac]) == (j in neighbors[ac]):
                raise ValueError("unclear endpoint")
            spokes.append(i if i in neighbors[ac] else j)
    if len(spokes) != n-1 or neighbors[ab].get(ac) != bc:
        raise ValueError("incorrect star")
    chart = {e: (0, j) for j, e in enumerate(spokes, start=1)}
    for i, j in combinations(range(1, n), 2):
        e = neighbors[spokes[i-1]].get(spokes[j-1])
        if e is not None:
            if e in chart:
                raise ValueError("reused label")
            chart[e] = (i, j)
    if set(chart) != set(cols) or len(basis(q, [cols[e] for e in spokes],
                                           height)) != height-n+1:
        raise ValueError("invalid spoke rank or edge list")

    # Consistent relative scales are forced at the reference triangle of
    # each spoke. Validate both the complete row identity and the word.
    potentials = [(0,)*height, cols[ab]]
    values = [0, labels[cols[ab]]]
    for e in spokes[1:]:
        target = cols[neighbors[ab][e]]
        choices = [k for k in range(1, q)
                   if norm(q, add(q, potentials[1], cols[e], -k))[0] == target]
        if len(choices) != 1:
            raise ValueError("ambiguous odd scale")
        k = choices[0]
        potentials.append(tuple(k*a % q for a in cols[e]))
        values.append(k*labels[cols[e]] % q)
    degree = [0]*n
    scales = {}
    for e, (i, j) in chart.items():
        x, lead = norm(q, add(q, potentials[j], potentials[i], -1))
        if x != cols[e] or (values[j]-values[i]-lead*labels[x]) % q:
            raise ValueError("edge column or supplied word disagrees")
        scales[e] = lead
        degree[i] += 1
        degree[j] += 1
    full = tuple(i for i, k in enumerate(degree) if k == n-1)
    if len(full) < required:
        raise ValueError("not a twelve-clique join")
    return Arm(chart, full, tuple(i for i in range(n) if i not in full),
               tuple(values), free), scales


def requested(arm):
    """The label list depends only on graph incidence, never on a word."""
    u, w = arm.universal, arm.other
    if len(u) > 15 or (len(u) == 15 and w):
        return ()
    rev = {e: j for j, e in arm.edges.items()}
    selected = []
    if w and len(u) < 14:
        for i, v in enumerate(w[:-1]):
            selected.append(rev[ordered(u[i % len(u)], v)])
    unused = list(u[min(len(u), len(selected)):])
    while len(unused) >= 3:
        a, b, c = unused[:3]
        selected.extend((rev[ordered(a, b)], rev[ordered(b, c)]))
        unused = unused[3:]
    if len(unused) == 2:
        selected.append(rev[ordered(u[0], unused[0])])
    return tuple(selected)


def worst(n):
    if n < 12:
        raise ValueError("at least twelve vertices")
    return (2*n)//3 if n <= 15 else max(n-13, (n+12)//3)


@dataclass(frozen=True)
class Coloring:
    vertices: tuple
    edges: tuple
    colors: tuple
    joint: tuple
    mapping: tuple


def read_pair(left, right, counterpart):
    """Return a checked coloring of the recovered old graph, or None.

    counterpart(left_label) returns only the right label of that same edge.
    Its promises are common incidence and no word-dependent side information.
    """
    u, w = len(left.universal), len(left.other)
    if (u, w) != (len(right.universal), len(right.other)):
        raise ValueError("incompatible joins")
    if u > 15 or (u == 15 and w) or not left.free or not right.free:
        return None
    if u == 14 and w:
        for arm in (left, right):
            if (any(i in arm.other and j in arm.other for i, j in arm.edges.values())
                    or len({arm.values[i] for i in arm.other}) != 1):
                return None

    def signatures(arm, names):
        result = {}
        for v in range(u+w):
            sig = (v in arm.universal, tuple(i for i, e in enumerate(names)
                                             if v in arm.edges[e]))
            result.setdefault(sig, []).append(v)
        return result

    names = requested(left)
    l = signatures(left, names)
    r = signatures(right, tuple(counterpart(e) for e in names))
    mapping = [-1]*(u+w)
    for s, vs in l.items():
        if len(vs) != len(r.get(s, ())):
            raise ValueError("incompatible correspondence")
        if len(vs) > 1 and (s[0] or u != 14):
            raise ValueError("ambiguous vertex identities")
        for i, j in zip(vs, r[s]):
            mapping[i] = j
    if {ordered(mapping[i], mapping[j]) for i, j in left.edges.values()} != set(
            right.edges.values()):
        raise ValueError("misaligned graph")
    pair = tuple((x, right.values[mapping[i]]) for i, x in enumerate(left.values))
    if any(pair[i] == pair[j] for i, j in left.edges.values()):
        return None
    V = tuple(v for v in range(u+w) if v not in left.universal[:12])
    E = tuple((i, j) for i, j in left.edges.values() if i in V and j in V)
    palette = sorted({pair[i] for i in V})
    coloring = {v: palette.index(pair[v]) for v in V}
    if len(palette) > 3 or any(coloring[a] == coloring[b] for a, b in E):
        raise ValueError("three-color verification failed")
    return Coloring(V, E, tuple(coloring[v] for v in V), pair, tuple(mapping))
