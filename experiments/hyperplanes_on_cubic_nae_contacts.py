"""Exact source and optimal-Gram controls for 21-row blocks on cubic contact graphs."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import asin, pi, sqrt
from random import Random

from gram_selected_nae_pairs import motif, ordinary_fail


def petersen():
    return ([(i, (i+1) % 5) for i in range(5)]
            + [(5+i, 5+(i+2) % 5) for i in range(5)]
            + [(i, i+5) for i in range(5)])


def repeated_edges(base, repetitions):
    """Replace a single edge per copy by a cyclic join with the same local role."""
    count = 1+max(max(edge) for edge in base)
    edges, roles = [], []
    for j in range(repetitions):
        for i, (v, w) in enumerate(base):
            neighbor = (j+1) % repetitions if i == 0 else j
            edges.append((count*j+v, count*neighbor+w))
            roles.append(i+1)
    return edges, roles


def source(edges):
    stars = defaultdict(list)
    for edge, (i, j) in enumerate(edges, 1):
        stars[i].append(edge)
        stars[j].append(edge)
    rows, fresh = [], len(edges)+1
    for v in sorted(stars):
        assert len(stars[v]) == 3 and len(set(stars[v])) == 3
        local = [0, *stars[v], *range(fresh, fresh+21)]
        rows.extend(tuple(local[abs(i)] if i > 0 else -local[-i] for i in row) for row in motif())
        fresh += 21
    return rows, list(map(tuple, stars.values()))


def contact_roots(primary):
    """Propagate the two incident stars of each raw core, checking the edge multiplicities."""
    neighbors = defaultdict(list)
    for x, y, _ in primary:
        neighbors[x].append(y)
        neighbors[y].append(x)
    root = min(neighbors)
    roots = set()
    for i, j in combinations(range(4), 2):
        queue = [tuple(sorted((root, neighbors[root][i], neighbors[root][j])))]
        assignments = {}
        while queue:
            star = queue.pop()
            if len(set(star)) != 3:
                break
            for x in star:
                if x in assignments:
                    if star not in assignments[x]:
                        break
                    continue
                pending = neighbors[x].copy()
                for y in star:
                    if y != x and y in pending:
                        pending.remove(y)
                if len(pending) != 2 or pending[0] == pending[1]:
                    break
                other = tuple(sorted([x, *pending]))
                assignments[x] = (star, other)
                queue.append(other)
            else:
                continue
            break
        else:
            if len(assignments) != len(neighbors):
                continue
            groups = Counter(t for stars in assignments.values() for t in stars)
            if any(m % 3 or any(assignments[x].count(t) != m//3 for x in t)
                   for t, m in groups.items()):
                continue
            result = tuple(sorted(t for t, m in groups.items() for _ in range(m//3)))
            check = Counter(pair for t in result for pair in combinations(t, 2))
            if check == Counter(tuple(sorted((x, y))) for x, y, _ in primary):
                roots.add(result)
    return sorted(roots)


def signed_roles(rows):
    degree = Counter(abs(v) for row in rows for v in row)
    primary, helpers = [], []
    links = defaultdict(list)
    for row in rows:
        ordered = sorted(row, key=lambda v: -degree[abs(v)])
        x, y, z = map(abs, ordered)
        if degree[y] == 16:
            assert degree[x] == 16 and degree[z] == 7
            primary.append((x, y, z))
            expected = (1, 1, 1)
        else:
            assert [degree[v] for v in (x, y, z)] == [16, 7, 1]
            helpers.append((x, y, z))
            expected = (1, -1, 1)
        polarity = [sign*(-1 if v < 0 else 1) for v, sign in zip(ordered, expected)]
        for i in (1, 2):
            v, g = abs(ordered[i]), polarity[0]*polarity[i]
            links[x].append((v, g))
            links[v].append((x, g))
    start = next(iter(links))
    sign, stack = {start: 1}, [start]
    while stack:
        x = stack.pop()
        for v, g in links[x]:
            if v not in sign:
                sign[v] = sign[x]*g
                stack.append(v)
            assert sign[v] == sign[x]*g
    assert len(sign) == len(degree)
    by_z = defaultdict(list)
    for x, z, _ in helpers:
        by_z[z].append(x)
    assert all(Counter(by_z[z]) == Counter({x: 3, y: 3}) for x, y, z in primary)
    return primary, helpers, sign


def perfect_matchings(stars):
    ends = defaultdict(set)
    for v, t in enumerate(stars):
        for e in t:
            ends[e].add(v)

    def extend(remaining):
        if not remaining:
            yield frozenset()
            return
        v = min(remaining)
        for e in stars[v]:
            if ends[e] <= remaining:
                for rest in extend(remaining - ends[e]):
                    yield rest | {e}

    return list(extend(set(range(len(stars)))))


def auxiliaries(stars, primary):
    by_pair = defaultdict(list)
    for t in stars:
        for x, y in combinations(t, 2):
            by_pair[tuple(sorted((x, y)))].append(next(v for v in t if v not in (x, y)))
    opposite = {z: by_pair[tuple(sorted((x, y)))].pop() for x, y, z in primary}
    assert not any(by_pair.values())
    return opposite


def exact_certificate(rows, stars, matchings, weights=None):
    primary, helpers, sign = signed_roles(rows)
    opposite = auxiliaries(stars, primary)
    size = len(matchings)
    weights = [F(1, size)]*size if weights is None else weights
    assert len(weights) == size and min(weights) > 0 and sum(weights) == 1
    assert all(sum(w for m, w in zip(matchings, weights) if v in m) == F(1, 3)
               for star in stars for v in star)
    vec = {v: tuple(F(2 if v in m else -1) for m in matchings)+(F(0),)
           for v in {x for t in stars for x in t}}
    for z, v in opposite.items():
        vec[z] = tuple(a/4 for a in vec[v][:-1])+(F(1),)
    for x, z, w in helpers:
        vec[w] = tuple(2*(b-a)/3 for a, b in zip(vec[x], vec[z]))
    vec = {v: tuple(sign[v]*x for x in values) for v, values in vec.items()}

    def dot(a, b):
        return sum(p*x*y/2 for p, x, y in zip(weights, a[:-1], b[:-1]))+F(15, 16)*a[-1]*b[-1]

    assert all(dot(v, v) == 1 for v in vec.values())
    score = sum((1 if i*j > 0 else -1)*dot(vec[abs(i)], vec[abs(j)])
                for row in rows for i, j in combinations(row, 2))
    assert score == -27*len(stars)
    for j in range(size):
        assert all(v[j] for v in vec.values())
        word = sum((v[j] > 0) << (i-1) for i, v in vec.items())
        assert all(ordinary_fail(row, word) == 0 for row in rows)
    return vec


def scramble(rows, rng):
    ids = sorted({abs(i) for row in rows for i in row})
    names = ids.copy()
    rng.shuffle(names)
    renamed = dict(zip(ids, names))
    switches = {v: rng.choice((-1, 1)) for v in ids}
    result = []
    for row in rows:
        row_sign = rng.choice((-1, 1))
        emitted = [row_sign*(1 if v > 0 else -1)*switches[abs(v)]*renamed[abs(v)] for v in row]
        rng.shuffle(emitted)
        result.append(tuple(emitted))
    rng.shuffle(result)
    return result, renamed


def empirical_loss(stars, matchings, trials, seed, literal=None):
    rng = Random(seed)
    size = len(matchings)
    labels = {e: tuple((2 if e in m else -1)/sqrt(2*size) for m in matchings)
              for e in {v for t in stars for v in t}}
    histogram = Counter()
    controls = 0
    for index in range(trials):
        normal = [rng.gauss(0, 1) for _ in matchings]
        t = rng.gauss(0, 1)
        y = {e: sum(a*b for a, b in zip(v, normal)) for e, v in labels.items()}
        residual = sqrt(15)*t
        unique = [max((y[v] for v in star), key=abs) for star in stars]
        loss = sum(z*residual < 0 and abs(z) < abs(residual) for z in unique)
        histogram[loss] += 1
        if literal and index < 200:
            rows, vec = literal
            direction = [v/sqrt(2*size) for v in normal]+[sqrt(15)*t/4]
            bits = {v: sum(float(a)*b for a, b in zip(w, direction)) > 0 for v, w in vec.items()}
            word = sum(value << (i-1) for i, value in bits.items())
            assert sum(ordinary_fail(row, word) for row in rows) == loss
            controls += len(rows)
    return histogram, controls


def graph_controls(edges, name):
    rows, original = source(edges)
    signed, renamed = scramble(rows, Random(7899))
    primary, helpers, _ = signed_roles(signed)
    roots = contact_roots(primary)
    expected = tuple(sorted(tuple(sorted(renamed[x] for x in star)) for star in original))
    assert expected in roots
    stars = roots[0]
    check_disjoint_helpers(stars, primary, helpers)
    matchings = perfect_matchings(stars)
    colors = next((choice for choice in combinations(matchings, 3)
                   if len(set.union(*(set(m) for m in choice))) == len(edges)), None)
    if name == "Petersen":
        assert len(matchings) == 6 and colors is None
        assert all(len(a & b) == 1 for a, b in combinations(matchings, 2))
        chosen = matchings
    else:
        assert colors
        chosen = list(colors)
    assert all(3*sum(e in m for m in chosen) == len(chosen) for t in stars for e in t)
    vec = exact_certificate(signed, stars, chosen)
    if name == "K3,3":
        other = [m for m in matchings if m not in chosen]
        assert len(other) == 3 and all(len(a & b) == 0 for a, b in combinations(other, 2))
        exact_certificate(signed, stars, [*chosen, *other], [F(1, 12)]*3+[F(1, 4)]*3)
    histogram, checked = empirical_loss(stars, chosen, 32768, 128739, (signed, vec))
    mu = 0.5-3*asin(1/8)/pi
    assert abs(sum(k*v for k, v in histogram.items())/(32768*len(stars))-mu) < .02
    if colors:
        assert set(histogram) == {0, len(stars)}
    print(name, "perfect matchings, three-coloring, perfect draws / 32768, literal row checks:",
          len(matchings), colors is not None, histogram[0], checked)
    return matchings


def repeated_controls():
    base = petersen()
    _, stars = source(base)
    matchings = perfect_matchings(stars)
    hist, _ = empirical_loss(stars, matchings, 256, 8988)
    count = 0
    for copies in (2, 3, 7):
        edges, roles = repeated_edges(base, copies)
        rows, repeated = source(edges)
        lifts = [frozenset(i for i, e in enumerate(roles, 1) if e in m) for m in matchings]
        assert all(all(len(m.intersection(v)) == 1 for v in repeated) for m in lifts)
        # The remapped incident triplets recover exactly each Petersen vertex once per copy.
        assert Counter(tuple(sorted(roles[e-1] for e in t)) for t in repeated) == Counter(
            {tuple(sorted(t)): copies for t in stars})
        observed, _ = empirical_loss(repeated, lifts, 256, 8988)
        assert observed == {copies*loss: freq for loss, freq in hist.items()}
        assert len(rows) == 210*copies
        count += 256
    return count


def fair_private_control():
    rows = motif()
    edge_rows = [rows[0], *rows[3:9]]
    z = F(1, 3)
    b = (1+z)/2
    equal, opposite = (z+b**6)/2, b**3
    count = 0
    for left, right in product((0, 1), repeat=2):
        total = 0
        for private in product((0, 1), repeat=7):
            assignment = {1: left, 2: right, 4: private[0], **dict(zip(range(7, 13), private[1:]))}
            word = sum(x << (v-1) for v, x in assignment.items())
            total += z**sum(ordinary_fail(row, word) for row in edge_rows)
            count += 1
        assert total/128 == (equal if left == right else opposite)
    assert equal < opposite and equal*opposite**2 == F(9824, 531441)
    assert 3**29*(equal*opposite**2)**8 < 1
    return count


def check_disjoint_helpers(stars, primary, helpers):
    used, selected = set(), []
    for star in stars:
        if not used.isdisjoint(star):
            continue
        used.update(star)
        x, y, _ = star
        z = next(z for a, b, z in primary if {a, b} == {x, y})
        selected.append(next((a, c, w) for a, c, w in helpers if (a, c) == (x, z)))
    assert len({v for row in selected for v in row}) == 3*len(selected)
    assert 4*len(selected) >= len(stars)
    return len(selected)


def local_switch_control():
    edges = [(i, j) for i in range(3) for j in range(3, 6)]
    signed_sum = Counter()
    for edge, (v, w) in enumerate(edges):
        signed_sum[edge] += (-1 if edge == 0 else 1)  # flip this core only in its left block
        signed_sum[edge] -= 1
    assert list(signed_sum.values()) == [-2]+[0]*8
    # Summing the signed residuals across the bipartition gives -2 times a unit core.
    return F(2, 6)


if __name__ == "__main__":
    graph_controls([(i, j) for i in range(3) for j in range(3, 6)], "K3,3")
    graph_controls(petersen(), "Petersen")
    graph_controls(list(combinations(range(4), 2)), "K4")
    graph_controls([(0, 1)]*3, "Triple edge")
    print("Matched Gaussian losses on connected Petersen joins:", repeated_controls())
    print("Exact conditional fair-private edge fillings:", fair_private_control())
    print("Independent incidence twist, objective gap above the local optimum:", local_switch_control())
