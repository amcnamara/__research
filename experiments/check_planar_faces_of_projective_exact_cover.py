"""Check planar and toroidal face propagation against independent covers and physical residues."""

from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import networkx as nx

from average_and_pointwise_projective_support import registered_prime
from check_balanced_incidence_projective_packing import physical
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_signed_degree_factor_prediction import packet
from check_tree_contractions_of_planar_exact_cover_packets import six_panel, tube
from counting_witnesses_from_prime_field_scores import padding_score
from pinned_gate_sign_cnf import zero_pad_rows
from planar_faces_of_projective_exact_cover import FaceCovers, face_core_score, face_core_words, face_padded_score
from signed_degree_factor_prediction import UnsupportedPackets
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def logical_rows(graph, sets):
    labels = {v: j for j, v in enumerate(sorted(sets, key=repr), 1)}
    return [tuple(labels[v] for v in graph[w]) for w in sorted(graph.nodes-sets, key=repr)]


def accepts(rows, word):
    return all(sum(((word >> (abs(v)-1)) & 1) == (v > 0) for v in row) == 1 for row in rows)


def direct_covers(rows):
    return {w for w in range(1 << len(rows)) if accepts(rows, w)}


def positive_covers(rows):
    """Independent Algorithm X on a positive incidence without a rotation or budget."""
    masks = {v: sum(1 << i for i, row in enumerate(rows) if v in row)
             for v in range(1, len(rows)+1)}
    full = (1 << len(rows))-1

    def visit(covered, word):
        if covered == full:
            yield word
            return
        options = min(([v for v in row if not masks[v] & covered]
                       for i, row in enumerate(rows) if not (covered >> i & 1)), key=len)
        for v in options:
            yield from visit(covered | masks[v], word | (1 << (v-1)))

    return set(visit(0, 0))


def subdivided_octahedron(k):
    cells = []
    for a, b, c in product((-1, 1), repeat=3):
        def vertex(i, j):
            return a*i, b*j, c*(k-i-j)

        for i in range(k):
            for j in range(k-i):
                cells.append((vertex(i, j), vertex(i+1, j), vertex(i, j+1)))
                if i+j < k-1:
                    cells.append((vertex(i+1, j), vertex(i, j+1), vertex(i+1, j+1)))
    owners = defaultdict(list)
    for i, cell in enumerate(cells):
        for x, y in combinations(cell, 2):
            owners[tuple(sorted((x, y)))].append(i)
    graph = nx.Graph(list(map(tuple, owners.values())))
    colors = nx.bipartite.color(graph)
    return logical_rows(graph, {v for v in graph if colors[v]})


def torus(k):
    def col(i, j):
        return 1+k*(i % k)+j % k

    rows = [(col(i, j), col(i+1, j), col(i, j+1)) for i in range(k) for j in range(k)]
    words = {sum(1 << (col(i, j)-1) for i in range(k) for j in range(k) if (i-j) % 3 == a)
             for a in range(3)} if k % 3 == 0 else set()
    return rows, words


def check_geometry(rng):
    tubes, octahedra, tori, rejected = [], [], [], []
    for length in (1, 2, 4, 8, 16, 32):
        graph, sets, _ = tube(length)
        rows = logical_rows(graph, sets)
        model = FaceCovers(rows, len(sets), 4)
        assert model.euler == 2 and model.boundary.bit_count() == 4
        actual = list(model.words())
        assert len(actual) == 3 and set(actual) == positive_covers(rows)
        tubes.append((length, len(rows), len(actual)))
    for k in (1, 2, 3, 4, 6, 9):
        rows = subdivided_octahedron(k)
        model = FaceCovers(rows, len(rows), 0)
        assert model.euler == 2 and not list(model.words())
        if k <= 3:
            assert not positive_covers(rows)
        squares = [face for face in model.faces[len(rows):] if face.bit_count() == 2]
        assert len(squares) == 6
        if k >= 3:
            assert all(not (a & b) for a, b in combinations(squares, 2))
            assert all(sum(bool(hexagon & s) for s in squares) <= 1
                       for hexagon in model.faces[len(rows):] if hexagon.bit_count() == 3)
        octahedra.append((k, len(rows)))
    for k in (4, 6, 7, 9, 12, 18, 30):
        rows, reference = torus(k)
        model = FaceCovers(rows, len(rows), 0)
        assert model.euler == 0 and set(model.words()) == reference
        tori.append((k, len(reference)))
    for r in (2, 3, 7, 12):
        g = nx.compose_all([six_panel(i) for i in range(r)])
        for i in range(r):
            g.remove_edge((i, 0, 0), (i, 1, 0))
            g.add_edge((i, 0, 0), ((i+1) % r, 1, 0))
        rows = logical_rows(g, {v for v in g if v[1] == 0})
        model = FaceCovers(rows, len(rows), len(rows))
        assert len(model.exceptional) == 2 and model.boundary.bit_count() == 4*r
        if r <= 3:
            assert len(set(model.words())) == len(positive_covers(rows)) == 2**r+1
        try:
            FaceCovers(rows, len(rows), 4)
        except UnsupportedPackets:
            rejected.append(r)
        else:
            raise AssertionError("an extensive exceptional boundary was accepted")
    controls = [subdivided_octahedron(1)]
    g = nx.circular_ladder_graph(6)
    controls.append(logical_rows(g, {v for v, c in nx.bipartite.color(g).items() if c}))
    g, sets, _ = tube(1)
    controls.append(logical_rows(g, sets))
    trials = Counter()
    for base in controls:
        for _ in range(65):
            gauges = [rng.choice((-1, 1)) for _ in base]
            rows = [tuple(v*gauges[v-1]*(1 if rng.random() < 0.87 else -1) for v in row)
                    for row in base]
            rng.shuffle(rows)
            model = FaceCovers(rows, len(rows), len(rows))
            words = list(model.words())
            assert len(set(words)) == len(words) and set(words) == direct_covers(rows)
            trials[bool(words)] += 1
    return tubes, octahedra, tori, rejected, sorted(trials.items())


def reference_score(fields, weights, words, p):
    answer = 0
    for w in words:
        val = 1
        for i, col in enumerate(fields, 1):
            b = (w >> (col-1)) & 1 if col else 0
            val = val*weights[i][b] % p
        answer += val
    return answer % p


def check_physical(rng):
    cases = []
    for length in (1, 4, 12, 32):
        graph, sets, _ = tube(length)
        rows = logical_rows(graph, sets)
        cases.append((rows, positive_covers(rows), 4))
    for k in (6, 12):
        rows, words = torus(k)
        cases.append((rows, words, 0))
    results = []
    for rows, words, limit in cases:
        core, fields = physical(rows, len(rows), compact=True)
        n, p = len(fields), registered_prime(len(fields))
        names = range(1, n+1)
        signed, labels, _, signs = scramble(core, names, dict.fromkeys(names, (1, 1)), rng)
        lifted = {tuple(w[labels[i]] for i in names) for w in face_core_words(signed, sorted(labels.values()), limit)}
        expected = {tuple(((w >> (c-1) & 1) if c else 0) ^ int(signs[i] < 0)
                          for i, c in enumerate(fields, 1)) for w in words}
        assert lifted == expected
        variable = next(j for j in range(1, len(rows)+1) if 0 < sum(w >> (j-1) & 1 for w in words) < len(words))
        site = fields.index(variable)+1
        n1 = sum(w >> (variable-1) & 1 for w in words)
        for trial in range(5):
            weights = {v: ((1, 1) if trial < 2 else (rng.randrange(1, p), rng.randrange(1, p))) for v in names}
            if trial == 1:
                weights[site] = (n1, (n1-len(words)) % p)
            if trial == 4:
                weights[site] = (0, 1)
            received = {labels[v]: weights[v][::signs[v]] for v in names}
            want = reference_score(fields, weights, words, p)
            assert face_core_score(signed, sorted(received), received, p, limit) == want
            if trial == 1:
                assert not want and all(weights[site])
        results.append((len(rows), n, len(words)))
    return results


def compressed_print(rows):
    # Each cubic equality is a directed implication cycle through one all-zero helper triple.
    size = len(rows)
    slots, clauses = Counter(), []
    fields = [j for j in range(1, size+1) for _ in range(3)]+[0]*(3*size)
    for j in range(size):
        ports = [3*j+k+1 for k in range(3)]
        pads = [3*size+v for v in ports]
        clauses.extend(zero_pad_rows(pads))
        for k in range(3):
            clauses.append((-ports[k], ports[(k+1) % 3], pads[k]))
    for row in rows:
        ports = []
        for lit in row:
            col = abs(lit)
            ports.append(3*(col-1)+slots[col]+1)
            slots[col] += 1
        clauses.extend(packet(tuple(ports), (1,), sum(int(v < 0) << j for j, v in enumerate(row))))
    assert all(s == 3 for s in slots.values())
    return clauses, fields


def check_full(rng):
    base = subdivided_octahedron(1)
    changed = list(base)
    changed[0] = (-base[0][0], *base[0][1:])
    results = []
    for rows in (base, changed):
        words = direct_covers(rows)
        assert bool(words) == (rows == changed)
        core, fields = compressed_print(rows)
        n, p = len(fields), registered_prime(len(fields))
        total = (n+16)**3
        names = range(1, total+1)
        printed = ternary_padded_formula(core, n, total, 1)
        assert max(Counter(abs(v) for row in printed for v in row).values()) == 8
        for w in words:
            bits = {v: (w >> (c-1) & 1) if c else 0 for v, c in enumerate(fields, 1)}
            assert literal_test(core, bits)
        for _ in range(2):
            points = {v: (rng.randrange(1, p), rng.randrange(1, p)) for v in names}
            raw = reference_score(fields, points, words, p)*padding_score(p, list(points.values())[n:]) % p
            signed, _, received, _ = scramble(printed, names, points, rng)
            assert face_padded_score(signed, received, p, 4) == raw
        results.append((total, p, len(words)))
    return results


if __name__ == "__main__":
    rng = Random(991713)
    print("Geometry and independent signed lists", check_geometry(rng), flush=True)
    print("Five physical residues per core", check_physical(rng), flush=True)
    print("Full signed proper prints", check_full(rng))
