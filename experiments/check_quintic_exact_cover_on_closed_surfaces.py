"""Compare the two surface decoders with direct covers, original clauses and registered scores."""

from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from balanced_incidence_projective_packing import signed_incidence
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_planar_faces_of_projective_exact_cover import accepts, positive_covers, reference_score
from check_signed_degree_factor_prediction import packet
from check_tree_contractions_of_planar_exact_cover_packets import six_panel
from counting_witnesses_from_prime_field_scores import padding_score
from pinned_gate_sign_cnf import zero_pad_rows
from quintic_exact_cover_on_closed_surfaces import (
    QuinticCovers, QuinticEmbedding, quintic_core_score, quintic_padded_score,
)
from signed_degree_factor_prediction import UnsupportedPackets
from typical_projective_scores_of_three_cnf import ternary_padded_formula


GRID_ROTATION = ((3, 4, 5, 6, 7), (3, 5, 4, 7, 6), (3, 6, 5, 7, 4),
                 (0, 1, 2), (0, 2, 1), (0, 1, 2), (0, 2, 1), (0, 1, 2))
PRISM_ROTATION = ((3, 7, 4, 5, 6), (3, 6, 7, 5, 4), (3, 4, 6, 5, 7),
                  (0, 1, 2), (0, 2, 1), (0, 1, 2), (0, 2, 1), (0, 2, 1))
ZERO = (0, 0)
A, B = (1, 0), (0, 1)
GRID_SHIFTS = ((ZERO,)*5, (ZERO, A, A, B, B), (ZERO, ZERO, B, B, (-1, 1)))
PRISM_SHIFTS = ((ZERO, ZERO, ZERO, ZERO, (-1, 0)), (ZERO,)*5, (A, A, ZERO, ZERO, ZERO))


def voltage(width, height, shifts=GRID_SHIFTS, base=GRID_ROTATION):
    """A set of type s in tile h meets row type j in tile h+shifts[s][j]."""
    n = 3*width*height

    def label(i, j, kind):
        tile = (i % width)*height+j % height
        return 3*tile+kind if kind < 3 else n+5*tile+kind-3

    rotation, rows = {}, []
    for i, j in product(range(width), range(height)):
        for s in range(3):
            rotation[label(i, j, s)] = [label(i+shifts[s][w-3][0], j+shifts[s][w-3][1], w)
                                        for w in base[s]]
        for w in range(3, 8):
            around = [label(i-shifts[s][w-3][0], j-shifts[s][w-3][1], s) for s in base[w]]
            rotation[label(i, j, w)] = around
            rows.append(tuple(v+1 for v in around))
    words = {sum(1 << j for j in range(s, n, 3)) for s in range(3)}
    return rows, rotation, words


def splice_genus_two():
    rows, rotation, _ = voltage(2, 1, ((ZERO,)*5,)*3)
    for i in (0, 1):
        old, new = 3*i, 3*(1-i)
        w = 6+5*i
        rotation[w] = [new if v == old else v for v in rotation[w]]
        rotation[old] = [6+5*(1-i) if v == w else v for v in rotation[old]]
        rows[5*i] = tuple(v+1 for v in rotation[w])
    return rows, rotation


def icosahedron():
    g = nx.icosahedral_graph()
    triples = [c for c in combinations(sorted(g), 3)
               if all(g.has_edge(u, v) for u, v in combinations(c, 2))]
    graph = nx.Graph((v, len(g)+i) for i, c in enumerate(triples) for v in c)
    planar, rotation = nx.check_planarity(graph)
    assert planar
    return [tuple(v+1 for v in c) for c in triples], rotation.get_data()


def triangular_grid(width, height):
    def site(i, j):
        return (i % width)*height+j % height

    return [face for i, j in product(range(width), range(height))
            for face in ((site(i, j), site(i+1, j), site(i, j+1)),
                         (site(i+1, j), site(i+1, j+1), site(i, j+1)))]


def incident_faces(faces, size):
    # Consecutive directed sides at a vertex order its incident triangles on the surface.
    links = [{} for _ in range(size)]
    for i, face in enumerate(faces):
        for j, v in enumerate(face):
            links[v][face[(j+1) % 3]] = (face[j-1], i)
    for link in links:
        v = next(iter(link))
        around = []
        while v in link:
            v, i = link.pop(v)
            around.append(i)
        assert not link
        yield around


def remove_triangles(faces, size, removed):
    kept = [i for i in range(len(faces)) if i not in removed]
    names = {i: size+j for j, i in enumerate(kept)}
    rotation = {v: [names[i] for i in around if i in names]
                for v, around in enumerate(incident_faces(faces, size))}
    rotation.update({names[i]: faces[i] for i in kept})
    rows = [tuple(v+1 for v in faces[i]) for i in kept]
    return rows, rotation


def flip_diagonal(faces, edge):
    incident = [(i, f[j-1], f[j], f[(j+1) % 3]) for i, f in enumerate(faces)
                for j in range(3) if {f[j-1], f[j]} == set(edge)]
    (i, a, b, c), (j, _, _, d) = incident
    faces[i], faces[j] = (c, a, d), (d, b, c)


def one_cover_torus():
    # The dual of this diagonal flip has two pentagons and two heptagons.
    primal = triangular_grid(3, 3)
    flip_diagonal(primal, (0, 1))
    marks = {(u, frozenset((a, b))) for a, b, u in
             [(0, 13, 3), (1, 6, 3), (4, 5, 5), (10, 11, 8), (9, 14, 7),
              (2, 15, 2), (3, 8, 4), (16, 17, 6), (7, 12, 7)]}
    cells, removed = [], set()
    for v, around in enumerate(incident_faces(primal, 9)):
        for j, a in enumerate(around):
            b = around[(j+1) % len(around)]
            if (v, frozenset((a, b))) in marks:
                removed.add(len(cells))
            cells.append((v, 9+a, 9+b))
    assert len(removed) == 9
    return remove_triangles(cells, 27, removed)


def empty_torus(octagon):
    faces = triangular_grid(3, 4)
    if octagon:
        for edge in ((5, 6), (4, 11), (2, 3), (1, 2)):
            flip_diagonal(faces, edge)
    return remove_triangles(faces, 12, {9, 12, 13, 16} if octagon else {0, 4, 9, 13})


def promoted_ring(r):
    graph = nx.compose_all([six_panel(i) for i in range(r)])
    for i in range(r):
        graph.remove_edge((i, 0, 0), (i, 1, 0))
        graph.add_edge((i, 0, 0), ((i+1) % r, 1, 0))
    assert nx.check_planarity(graph)[0]
    rows = []
    for i, j in product(range(r), range(6)):
        row = tuple(1+6*h+s for h, _, s in graph[i, 1, j])
        rows.extend([row] * (1+int(j % 3 != 2)))
    return rows


def checked_words(model, rotation, genus):
    surface = QuinticEmbedding(model, rotation)
    found = list(surface.words(genus))
    assert surface.genus == genus and len(found) == len(set(found))
    return set(found), Counter(map(len, surface.faces[len(model.rows):]))


def audit_slots(model, surface, word):
    slots, deficit, irregular, octagons, missed = Counter(), 0, 0, 0, 0
    for face in surface.faces[len(model.rows):]:
        k = len(face)
        if k == 2:
            continue
        selected = [j for j, v in enumerate(face) if word >> v & 1]
        for j in selected:
            slots.update((face[j-1], face[(j+1) % k]))
        d = k-2-len(selected)
        assert d >= 0
        deficit += d
        if d:
            irregular += k
        elif k == 4:
            octagons += 1
        elif tuple(sorted(face)) not in model.derived:
            assert k == 3
            missed += 1
    budget = 4*surface.genus-4
    false = {v for v in range(model.size) if not word >> v & 1}
    assert slots.keys() == false
    excess = sum(slots.values())-len(false)
    assert excess+2*deficit == 2*budget and irregular <= 6*deficit
    assert 4*octagons <= 2*excess and 2*missed <= 2*excess+irregular
    assert len(model.walks) <= 1+irregular+4*octagons+3*missed <= 1+15*budget


def arbitrary_controls(rng):
    n = 6
    base, _, _ = voltage(2, 1)
    covered = Counter()
    for _ in range(140):
        rows = [list(row) for row in base]
        for _ in range(27):
            a, b = rng.sample(rows, 2)
            i, j = rng.randrange(3), rng.randrange(3)
            if a[i] not in b and b[j] not in a:
                a[i], b[j] = b[j], a[i]
        try:
            model = QuinticCovers(rows, n)
        except UnsupportedPackets:
            continue
        rotation = {v: [] for v in range(n+len(rows))}
        for i, row in enumerate(model.rows, n):
            for v in row:
                rotation[i].append(v)
                rotation[v].append(i)
        for around in rotation.values():
            rng.shuffle(around)
        surface = QuinticEmbedding(model, rotation)
        reference = {w for w in range(1 << n) if accepts(rows, w)}
        assert set(model.words(surface.genus)) == reference
        rotated = list(surface.words(surface.genus))
        assert len(rotated) == len(reference) and set(rotated) == reference
        for word in reference:
            audit_slots(model, surface, word)
        covered[bool(reference)] += 1
    return sorted(covered.items())


def check_geometry(rng):
    grids, strips = [], []
    for k in (1, 2, 3, 5, 12, 20):
        rows, rotation, reference = voltage(k, k)
        n = 3*k*k
        model = QuinticCovers(rows, n)
        actual, counts = checked_words(model, rotation, 1)
        assert actual == set(model.words()) == reference
        assert counts == {2: 6*k*k, 3: k*k}
        if k <= 3:
            assert positive_covers(rows) == actual
            assert len(model.walks) == 1 and len(model.derived) == k*k
            for word in actual:
                audit_slots(model, QuinticEmbedding(model, rotation), word)
        grids.append((n, len(actual)))
    for length in (2, 3, 6, 11, 32):
        rows, rotation, reference = voltage(length, 1, PRISM_SHIFTS, PRISM_ROTATION)
        n = 3*length
        plain = [frozenset(((i-1) % n+1, i+1, (i+1) % n+1)) for i in range(n)
                 for _ in range(1+int(i % 3 != 2))]
        assert Counter(map(frozenset, rows)) == Counter(plain)
        model = QuinticCovers(rows, n)
        actual, counts = checked_words(model, rotation, 1)
        assert actual == set(model.words()) == reference and sum(counts.values()) == 7*length
        strips.append((n, len(actual)))
    rows, rotation = icosahedron()
    model = QuinticCovers(rows, 12)
    assert all(len(c) == 1 for c in model.odd)
    assert checked_words(model, rotation, 0) == (set(), {2: 30})
    assert not set(model.words()) and not positive_covers(rows)
    extra = []
    for octagon in (False, True):
        rows, rotation = empty_torus(octagon)
        model = QuinticCovers(rows, 12)
        actual, counts = checked_words(model, rotation, 1)
        assert not actual and not set(model.words()) and not positive_covers(rows)
        assert max(counts) == 3+int(octagon)
        extra.append((len(actual), sorted(counts.items())))
    rows, rotation = one_cover_torus()
    model = QuinticCovers(rows, 27)
    actual, counts = checked_words(model, rotation, 1)
    assert actual == set(model.words()) == positive_covers(rows) == {(1 << 9)-1}
    assert len(model.walks) == 1 and len(model.derived) == 9 and counts == {2: 54, 3: 9}
    audit_slots(model, QuinticEmbedding(model, rotation), next(iter(actual)))
    extra.append((len(actual), sorted(counts.items())))
    rows, rotation = splice_genus_two()
    model = QuinticCovers(rows, 6)
    actual, faces = checked_words(model, rotation, 2)
    assert actual == set(model.words(2)) == positive_covers(rows) and len(actual) == 5
    assert len(model.walks) == 2 and not set(model.words(1))
    try:
        list(QuinticEmbedding(model, rotation).words(1))
    except UnsupportedPackets:
        pass
    else:
        raise AssertionError("accepted a supplied genus-two rotation under a torus bound")
    for _ in range(35):
        n = 6
        gauges = [rng.choice((-1, 1)) for _ in range(n)]
        signed = [tuple(v*gauges[v-1] for v in row) for row in rows]
        expected = {w for w in range(1 << n) if accepts(signed, w)}
        signed_model = QuinticCovers(signed, n)
        assert checked_words(signed_model, rotation, 2)[0] == set(signed_model.words(2)) == expected
    rings = []
    for r in (2, 3, 5, 9):
        promoted = promoted_ring(r)
        model = QuinticCovers(promoted, 6*r)
        reference = positive_covers(promoted)
        assert set(model.words(r+1)) == reference
        count = len(reference)
        assert count == 2**r+1
        rings.append((r, len(model.walks), count))
    return grids, strips, extra, sorted(faces.items()), rings


def physical(rows):
    """Two ternary equalities and five distinct exact-one ports per logical variable."""
    size = max(abs(v) for row in rows for v in row)
    clauses, fields, used = [], [j+1 for j in range(size) for _ in range(11)], Counter()
    fields += [0]*(11*size)
    for j in range(size):
        e0, e1, e2, f2, e3, e4, *q = range(11*j+1, 11*j+12)
        clauses.extend(packet((e0, e1, e2), (0, 3)))
        clauses.extend(packet((f2, e3, e4), (0, 3)))
        for cycle in ((e0, q[0]), (e1, q[1]), (e2, f2, q[2]), (e3, q[3]), (e4, q[4])):
            for i, v in enumerate(cycle):
                clauses.append((-v, cycle[(i+1) % len(cycle)], 11*size+v))
    for first in range(11*size+1, 22*size+1, 3):
        clauses.extend(zero_pad_rows((first, first+1, first+2)))
    for row in rows:
        ports = []
        for lit in row:
            v = abs(lit)
            ports.append(11*(v-1)+7+used[v])
            used[v] += 1
        signs = sum(int(v < 0) << i for i, v in enumerate(row))
        clauses.extend(packet(tuple(ports), (1,), signs))
    assert all(c == 5 for c in used.values())
    assert max(Counter(abs(v) for row in clauses for v in row).values()) == 8
    return clauses, fields


def check_physical(rng):
    rows0, _ = icosahedron()
    single, _ = one_cover_torus()
    double, _ = splice_genus_two()
    cases = [(rows0, set(), 1), (single, {(1 << 9)-1}, 1), (double, positive_covers(double), 2)]
    for k in (1, 2, 4):
        rows, _, words = voltage(k, k)
        cases.append((rows, words, 1))
    results = []
    for base, reference, genus in cases:
        size = max(max(row) for row in base)
        gauge = rng.randrange(1 << size)
        rows = [tuple(-v if gauge >> (v-1) & 1 else v for v in row) for row in base]
        expected = {w ^ gauge for w in reference}
        core, fields = physical(rows)
        n, p = len(fields), registered_prime(len(fields))
        names = range(1, n+1)
        signed, labels, _, signs = scramble(core, names, dict.fromkeys(names, (1, 1)), rng)
        received = sorted(labels.values())
        instance = signed_incidence(signed, received)
        assert instance is not None and len(instance.rows) == len(rows) and instance.size == size
        actual = []
        for w in QuinticCovers(instance.rows, size).words(genus):
            bits = {v: ((w >> (j-1) & 1) if j else 0) ^ flip
                    for v, (j, flip) in instance.readout.items()}
            assert literal_test(signed, bits)
            actual.append(tuple(bits[labels[v]] ^ int(signs[v] < 0) for v in names))
        assert set(actual) == {tuple((w >> (j-1) & 1) if j else 0 for j in fields) for w in expected}
        for trial in range(5):
            weights = {v: (1, 1) if trial <= 1 else (rng.randrange(1, p), rng.randrange(1, p))
                       for v in names}
            if len(expected) > 1 and trial == 1:
                n1 = sum(w & 1 for w in expected)
                weights[1] = (n1, (n1-len(expected)) % p)
                assert all(weights[1])
            if trial == 4:
                weights[1] = (1, 0)
            recv = {labels[v]: weights[v][::signs[v]] for v in names}
            want = reference_score(fields, weights, expected, p)
            assert quintic_core_score(signed, received, recv, p, genus) == want
            if trial == 1 and len(expected) != 1:
                assert want == 0
        results.append((size, n, len(expected)))
    return results


def check_full(rng):
    rows, _, words = voltage(1, 1)
    core, fields = physical(rows)
    n, p = len(fields), registered_prime(len(fields))
    total = (n+16)**3
    names = range(1, total+1)
    printed = ternary_padded_formula(core, n, total, 7)
    assert max(Counter(abs(v) for row in printed for v in row).values()) == 8
    # Pin the exterior to a known alternating path with a satisfied pad and unit activities.
    # The independent path recurrence also verifies the exact scalar of the full print.
    weights = {v: (rng.randrange(1, p), rng.randrange(1, p)) if v <= n else (1, 1)
               for v in names}
    for i in range(n+1, total-2):
        weights[i] = (1, 0) if (i-n) % 2 else (0, 1)
    expected = reference_score(fields, weights, words, p)*padding_score(p, list(weights.values())[n:]) % p
    assert expected
    signed, _, recv, _ = scramble(printed, names, weights, rng)
    assert quintic_padded_score(signed, recv, p) == expected
    return total, p, expected


if __name__ == "__main__":
    rng = Random(531105)
    print("Surface decoders, prism and promoted ring", check_geometry(rng), flush=True)
    print("Original physical words and five scores per core", check_physical(rng), flush=True)
    print("Full registered signed print", check_full(rng), flush=True)
    print("Arbitrary rotations checked against exhaustive words", arbitrary_controls(rng))
