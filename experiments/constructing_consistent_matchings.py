"""Finite count-profile interpolation and connected copy-agreement controls."""

from collections import defaultdict, deque
from itertools import combinations, product
from math import log2
from random import Random


FIELD = 65537


def matchings(vertices):
    if not vertices:
        yield ()
        return
    for pos in range(1, len(vertices)):
        for tail in matchings(vertices[1:pos] + vertices[pos + 1:]):
            yield ((vertices[0], vertices[pos]),) + tail


def pfaffian(matrix):
    if not matrix:
        return 1
    value = 0
    for j in range(1, len(matrix)):
        if matrix[0][j]:
            rest = [i for i in range(1, len(matrix)) if i != j]
            sub = [[matrix[i][k] for k in rest] for i in rest]
            value += (-1) ** (j + 1) * matrix[0][j] * pfaffian(sub)
    return value % FIELD


def interpolate(values):
    """Newton forward interpolation over the fixed prime field."""
    coefficients = [0] * len(values)
    basis = [1]
    for degree in range(len(coefficients)):
        weight = values[0]
        for j, term in enumerate(basis):
            coefficients[j] = (coefficients[j] + weight * term) % FIELD
        values = [(b - a) % FIELD for a, b in zip(values, values[1:])]
        inverse = pow(degree + 1, -1, FIELD)
        extended = [0] * (len(basis) + 1)
        for j, term in enumerate(basis):
            extended[j] -= degree * term
            extended[j + 1] += term
        basis = [x * inverse % FIELD for x in extended]
    return coefficients


def interpolation_control():
    rng = Random(817)
    vertices = tuple(range(6))
    edges = tuple(combinations(vertices, 2))
    color = {edge: rng.randrange(3) for edge in edges}
    costs = {edge: int(edge in ((0, 1), (1, 3), (2, 5))) for edge in edges}
    scalars = {edge: rng.randrange(1, FIELD) for edge in edges}
    true_profiles = set()
    for matching in matchings(vertices):
        if sum(costs[e] for e in matching) == 0:
            true_profiles.add(tuple(sum(color[e] == i for e in matching) for i in range(3)))

    def support(direction):
        # Zero cost means coefficient z^0 here. Evaluations use the numeric Pfaffian.
        degree = 3 * max(direction)
        values = []
        for t in range(degree + 1):
            matrix = [[0] * len(vertices) for _ in vertices]
            for u, v in edges:
                if not costs[u, v]:
                    value = scalars[u, v] * pow(t, direction[color[u, v]], FIELD) % FIELD
                    matrix[u][v], matrix[v][u] = value, -value
            values.append(pfaffian(matrix))
        return {j for j, coefficient in enumerate(interpolate(values)) if coefficient}

    direction = (2, 5, 11)
    # Sampled integer keys can collide. This deterministic control tries a second projection.
    if len({sum(x * y for x, y in zip(direction, a)) for a in true_profiles}) < len(true_profiles):
        direction = (1, 4, 16)
    keys = support(direction)
    profiles = {key: [] for key in keys}
    for j in range(3):
        projected = support(tuple(4 * x + (i == j) for i, x in enumerate(direction)))
        for key in keys:
            residues = [x % 4 for x in projected if x // 4 == key]
            assert len(residues) == 1
            profiles[key].append(residues[0])
    assert {tuple(a) for a in profiles.values()} == true_profiles
    return len(keys)


def triangle_chain(r, no=False, bridge=True, chords=True):
    vertices = 2 * r + 1
    phases = [Random(719 + i).randrange(2) for i in range(vertices)]
    signed_edges = []
    for j in range(r):
        u = 2 * j
        pairs = [(u, u + 1), (u + 1, u + 2)]
        if chords:
            pairs.append((u, u + 2))
        for a, b in pairs:
            signed_edges.append((a, b, phases[a] ^ phases[b] ^ (no and b - a == 2)))
    rows, links = [], []
    ports = defaultdict(list)
    spectator = vertices
    for edge, (a, b, parity) in enumerate(signed_edges):
        for first in range(2):
            second = first ^ parity ^ 1
            lit_a = (a, 1 ^ first)
            lit_b = (b, 1 ^ second)
            for sign in range(2):
                row = len(rows)
                rows.append((lit_a, lit_b, (spectator, sign)))
                ports[a, edge].append(3 * row)
                ports[b, edge].append(3 * row + 1)
            links.append((3 * row - 1, 3 * row + 2))
            spectator += 1
        left_ports = ports[a, edge]
        links.append((left_ports[0], left_ports[2]))
        del left_ports[::2]
    if bridge:
        for site in range(vertices):
            incident = [e for e in range(len(signed_edges)) if (site, e) in ports]
            for e, f in zip(incident, incident[1:]):
                links.append((ports[site, e].pop(), ports[site, f].pop()))
    leaders = list(range(3 * len(rows)))
    used = set()
    for left, right in links:
        assert left not in used and right not in used
        used.update((left, right))
        assert rows[left // 3][left % 3][0] == rows[right // 3][right % 3][0]
        leaders[right] = left
    group_sites = {}
    group_rows = []
    for i, row in enumerate(rows):
        group_row = []
        for k, (site, sign) in enumerate(row):
            group = leaders[3 * i + k]
            group_sites[group] = site
            group_row.append((group, sign))
        group_rows.append(group_row)
    return rows, group_rows, group_sites, phases, signed_edges


def complete(rows, pins):
    """Unit propagation leaves degree-at-most-two clauses with a Hall transversal."""
    assigned = dict(pins)
    while True:
        residual = []
        changed = False
        for row in rows:
            if any(assigned.get(g) == sign for g, sign in row):
                continue
            free = [(g, sign) for g, sign in row if g not in assigned]
            if not free:
                return None
            if len(free) == 1:
                g, sign = free[0]
                assigned[g] = sign
                changed = True
            else:
                residual.append(free)
        if not changed:
            break

    owner = {}

    def augment(i, seen):
        for g, _ in residual[i]:
            if g in seen:
                continue
            seen.add(g)
            if g not in owner or augment(owner[g], seen):
                owner[g] = i
                return True
        return False

    for i in range(len(residual)):
        assert augment(i, set())
    for g, i in owner.items():
        assigned[g] = dict(residual[i])[g]
    for row in rows:
        for g, _ in row:
            assigned.setdefault(g, 0)
        assert any(assigned[g] == sign for g, sign in row)
    return assigned


def component_rows(rows):
    adjacency = defaultdict(list)
    for i, row in enumerate(rows):
        for g, _ in row:
            adjacency[g].append(i)
    remaining = set(range(len(rows)))
    components = []
    while remaining:
        stack = [remaining.pop()]
        indices = []
        while stack:
            i = stack.pop()
            indices.append(i)
            for g, _ in rows[i]:
                for j in adjacency[g]:
                    if j in remaining:
                        remaining.remove(j)
                        stack.append(j)
        components.append([rows[i] for i in indices])
    return components


def gf2_rank(columns):
    pivots = {}
    for col in columns:
        while col:
            i = col.bit_length()
            if i not in pivots:
                pivots[i] = col
                break
            col ^= pivots[i]
    return len(pivots)


def connected_control(r, no):
    rows, relaxed, sites, phases, edges = triangle_chain(r, no)
    v, m = len(phases), len(rows)
    assert len(component_rows(relaxed)) == 1

    def pins(partial):
        return {g: partial[x] for g, x in sites.items() if x in partial}

    prefixes = [()]
    widths = []
    for k in range(v):
        prefixes = [prefix + (bit,) for prefix in prefixes for bit in (0, 1)
                    if complete(relaxed, pins(dict(enumerate(prefix + (bit,))))) is not None]
        widths.append(len(prefixes))
    assert widths == ([2, 2] + [0] * (v - 2) if no else [2] * v)
    for prefix in prefixes:
        assignment = complete(relaxed, pins(dict(enumerate(prefix))))
        old = {sites[g]: bit for g, bit in assignment.items()}
        assert all(any(old[site] == sign for site, sign in row) for row in rows)

    for bits in product(range(2), repeat=r):
        assert complete(relaxed, pins(dict(zip(range(1, v, 2), bits)))) is not None
    best = m
    for word in product(range(2), repeat=v):
        # Spectators may be set to zero in every row. The loss is invariant.
        loss = sum(not any((word[x] if x < v else 0) == s for x, s in row) for row in rows)
        assert loss == sum((word[a] ^ word[b]) != parity for a, b, parity in edges)
        best = min(best, loss)
    assert best == (r if no else 0)
    if no:
        return widths, best, None

    boundary = {g for g, x in sites.items() if x < v}
    frozen = {next(g for g, sign in row[:2] if phases[sites[g]] == sign) for row in relaxed}
    assert len(boundary) == 5 * len(edges) + v
    free = boundary - frozen
    columns = defaultdict(int)
    j = 0
    for site in range(v):
        group_list = sorted(g for g in boundary if sites[g] == site)
        for g in group_list[1:]:
            columns[group_list[0]] |= 1 << j
            columns[g] |= 1 << j
            j += 1
    rank = gf2_rank(columns[g] for g in free)
    assert rank >= 3 * r
    # Each row has a true frozen group, certifying every simultaneous free flip.
    assert all(any(g in frozen and phases[sites[g]] == sign for g, sign in row[:2])
               for row in relaxed)
    return widths, best, rank


def join_control(r):
    rows, relaxed, sites, phases, edges = triangle_chain(r, bridge=False, chords=False)
    components = component_rows(relaxed)
    tables = {}
    for component in components:
        groups = {g for row in component for g, _ in row}
        a, b = sorted({sites[g] for g in groups if sites[g] < len(phases)})
        table = {}
        for left, right in product(range(2), repeat=2):
            pinned = {g: (left if sites[g] == a else right)
                      for g in groups if sites[g] in (a, b)}
            completion = complete(component, pinned)
            if completion is not None:
                table[left, right] = completion
        assert len(table) == 2
        tables[a, b] = table
    suffix = {0, 1}
    for a, b, _ in reversed(edges):
        tables[a, b] = {pair: entry for pair, entry in tables[a, b].items() if pair[1] in suffix}
        suffix = {pair[0] for pair in tables[a, b]}
    old = {0: min(suffix)}
    for a, b, _ in edges:
        pair = next(pair for pair in tables[a, b] if pair[0] == old[a])
        for g, bit in tables[a, b][pair].items():
            assert old.setdefault(sites[g], bit) == bit
    assert all(any(old[site] == sign for site, sign in row) for row in rows)
    return len(components)



def repair_step(rows, bits):
    occurrences = defaultdict(list)
    for i, row in enumerate(rows):
        for g, _ in row:
            occurrences[g].append(i)
    truths = [[g for g, sign in row if bits[g] == sign] for row in rows]
    failures = {i for i, true in enumerate(truths) if not true}
    if not failures:
        return set(), failures
    queue = deque((i, ()) for i in failures)
    visited = set(failures)
    while queue:
        i, path = queue.popleft()
        for g, sign in rows[i]:
            if bits[g] == sign:
                continue
            new_path = path + (g,)
            assert len(set(new_path)) == len(new_path)
            others = [j for j in occurrences[g] if j != i]
            if others and truths[others[0]] == [g]:
                child = others[0]
                assert child not in visited
                visited.add(child)
                queue.append((child, new_path))
            else:
                assert len(new_path) <= 1 + int(log2(len(rows) / len(failures)))
                return set(new_path), failures
    raise AssertionError("Every branch exceeded the number of clauses")


def cyclic_repair_control():
    rng = Random(8152)
    checks = 0
    for _ in range(48):
        raw = [[(v, rng.randrange(2)) for v in rng.sample(range(5), 3)] for _ in range(8)]
        by_site = defaultdict(list)
        for i, row in enumerate(raw):
            for j, (v, _) in enumerate(row):
                by_site[v].append(3 * i + j)
        sites = {}
        labels = {}
        for v, ports in by_site.items():
            rng.shuffle(ports)
            while ports:
                g = ports.pop()
                sites[g] = v
                labels[g] = g
                if ports and rng.randrange(4):
                    labels[ports.pop()] = g
        rows = [[(labels[3 * i + j], sign) for j, (_, sign) in enumerate(row)]
                for i, row in enumerate(raw)]
        for word in product(range(2), repeat=5):
            bits = {g: word[x] for g, x in sites.items()}
            while True:
                changes, failures = repair_step(rows, bits)
                if not changes:
                    break
                for g in changes:
                    bits[g] ^= 1
                residual = {i for i, row in enumerate(rows)
                            if not any(bits[g] == s for g, s in row)}
                assert residual < failures
            checks += 1
    # A permissible nonshortest repair whose final occurrence returns to its root.
    rows = [[(0, 1), (1, 1), (2, 1)], [(0, 0), (1, 1), (3, 1)]]
    bits = [0, 0, 0, 0]
    assert [any(bits[g] == s for g, s in row) for row in rows] == [False, True]
    bits[0] = bits[1] = 1
    assert all(any(bits[g] == s for g, s in row) for row in rows)
    return checks


def repair_distance_control():
    # Depth two gives one root and three critical clauses. Paired ports represent
    # the same edge variable. Every one of its 512 old words is a distance query.
    rows = [[(0, 1), (1, 1), (2, 1)]]
    rows += [[(i, 0), (3 + 2 * i, 1), (4 + 2 * i, 1)] for i in range(3)]
    words = list(product(range(2), repeat=9))

    def loss(word):
        return sum(not any(word[x] == s for x, s in row) for row in rows)

    weights = [2] * 3 + [1] * 6
    distances = [sum(bit * weight for bit, weight in zip(word, weights)) for word in words]
    # The binary integer masks use the same ordering as itertools.product.
    passing = [i for i, word in enumerate(words) if not loss(word)]
    for i, word in enumerate(words):
        f = loss(word)
        nearest = min(distances[i ^ j] for j in passing)
        upper = 2 * sum(1 + int(log2(len(rows) / j)) for j in range(1, f + 1))
        assert f <= nearest <= upper
        if i == 0:
            assert nearest == 3 and f == 1
    return len(words)


if __name__ == "__main__":
    count = interpolation_control()
    r = 4
    yes_widths, yes_min, rank = connected_control(r, False)
    no_widths, no_min, _ = connected_control(r, True)
    local = join_control(r)
    print(f"Numeric Pfaffian recovered {count} optimal-face count profiles.")
    print(f"Connected {12*r}-clause controls: YES widths {yes_widths}, NO widths {no_widths}.")
    print(f"Native minima {yes_min}/{no_min}; >= {2**r} histogram keys on each; YES free-cube rank {rank}.")
    print(f"{local} independent edge tables of size two joined to a verified native word.")
    print(f"All {repair_distance_control()} old tree words satisfy the constructive distance bound.")
    print(f"Alternating repairs passed on {cyclic_repair_control()} old words with random occurrence pairings.")
