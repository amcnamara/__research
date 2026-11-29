"""Enumerate cubic planar exact covers using complementary face loads and score the physical print."""

from collections import Counter, deque
from itertools import product

import networkx as nx

from balanced_incidence_projective_packing import signed_incidence
from projective_edge_bases_for_planar_packets import signed_padded_score
from signed_degree_factor_prediction import UnsupportedPackets


def incidence_faces(graph):
    """Use a plane rotation or certify a closed hexagonal surface from its six-cycles."""
    planar, embedding = nx.check_planarity(graph)
    if planar:
        faces, seen = [], set()
        for a, b in embedding.edges():
            if (a, b) not in seen:
                faces.append(embedding.traverse_face(a, b, seen))
        return faces

    faces = []
    for start in graph:
        pending = [(start,)]
        while pending:
            path = pending.pop()
            if len(path) == 6:
                if start in graph[path[-1]] and path[1] < path[-1]:
                    faces.append(path)
            else:
                pending.extend(path+(v,) for v in graph[path[-1]] if v > start and v not in path)
    # At each cubic vertex each pair of incident edges must be a corner of exactly one cell.
    corners = Counter((v, *sorted((face[i-1], face[(i+1) % 6])))
                      for face in faces for i, v in enumerate(face))
    if len(corners) != 3*len(graph) or any(count != 1 for count in corners.values()):
        raise UnsupportedPackets("six-cycles do not certify a closed cubic hexagonal surface")
    return faces


class FaceCovers:
    """An embedding of the received signed incidence, with costs for exceptional boundaries."""

    def __init__(self, rows, size, boundary_limit):
        if boundary_limit < 0:
            raise ValueError("expected a nonnegative exceptional boundary budget")
        if size == 0 or len(rows) != size or any(len(row) != 3 for row in rows):
            raise UnsupportedPackets("expected equally many cubic set and element nodes")
        counts = Counter(abs(v) for row in rows for v in row)
        if any(counts[j] != 3 for j in range(1, size+1)):
            raise UnsupportedPackets("every equality variable must have three incidences")
        negatives = Counter(-v for row in rows for v in row if v < 0)
        self.gauge = sum(1 << (j-1) for j in counts if negatives[j] >= 2)
        graph = nx.Graph()
        self.triangles, self.signs = [], []
        for i, row in enumerate(rows):
            nodes = [abs(lit)-1 for lit in row]
            if len(set(nodes)) != 3:
                raise UnsupportedPackets("expected three distinct columns in each row")
            graph.add_edges_from((j, size+i) for j in nodes)
            mask = sum(1 << j for j in nodes)
            negative = sum(1 << j for j, v in zip(nodes, row) if v < 0)
            self.triangles.append(mask)
            self.signs.append(negative ^ (mask & self.gauge))
        if not nx.is_connected(graph):
            raise UnsupportedPackets("expected a connected incidence")
        self.size = size
        self.faces, self.exceptional = self.triangles.copy(), set()
        self.bad = {i for i in range(size) if self.signs[i]}
        dual = [[] for _ in range(size)]
        self.boundary = 0
        for face in incidence_faces(graph):
            if len(face) < 4 or len(face) != len(set(face)):
                raise UnsupportedPackets("expected simple boundaries on all incidence faces")
            vars_on_face = sum(1 << v for v in face if v < size)
            old = len(self.faces)
            self.faces.append(vars_on_face)
            dual.append([])
            if len(face) > 6 or any(v-size in self.bad for v in face if v >= size):
                self.exceptional.add(old)
                self.boundary |= vars_on_face
            for j, v in enumerate(face):
                if v >= size:
                    edge = (1 << face[j-1]) | (1 << face[(j+1) % len(face)])
                    dual[v-size].append((old, edge))
                    dual[old].append((v-size, edge))
        if self.boundary.bit_count() > boundary_limit:
            raise UnsupportedPackets("too many variables on exceptional face boundaries")
        self.euler = len(self.faces)-2*size
        assert self.euler in (0, 2)

        self.seed = dual[0][0][1]
        self.order = []
        pending, visited = deque([(0, self.seed)]), {0}
        while pending:
            v, shared = pending.popleft()
            self.order.append((v, shared))
            for w, edge in dual[v]:
                if w not in visited:
                    visited.add(w)
                    pending.append((w, edge))
        assert len(self.order) == len(self.faces)

    def words(self):
        """Yield each logical word in the received column convention exactly once."""
        pinned = self.boundary | self.seed
        fields = [1 << j for j in range(self.size) if pinned >> j & 1]
        short_count = self.size+self.euler-len(self.exceptional)
        for values in product((0, 1), repeat=len(fields)):
            ones = sum(bit for bit, value in zip(fields, values) if value)
            if any(((ones ^ self.signs[i]) & self.triangles[i]).bit_count() != 1 for i in self.bad):
                continue
            targets = [1]*self.size
            for i in self.bad:
                targets[i] = (ones & self.triangles[i]).bit_count()
            total = sum(targets)
            old_load = sum((ones & self.faces[i]).bit_count() for i in self.exceptional)
            empty = short_count+old_load-total
            if total % 3 == 0 and 0 <= empty <= short_count:
                yield from self._propagate(pinned, ones, targets, empty)

    def _propagate(self, known, ones, targets, empty):
        stack = [(0, known, ones, empty)]
        while stack:
            step, known, ones, budget = stack.pop()
            if step == len(self.order):
                if budget == 0:
                    assert known.bit_count() == self.size
                    yield ones ^ self.gauge
                continue
            face, shared = self.order[step]
            assert shared & known == shared
            if face in self.exceptional:
                stack.append((step+1, known, ones, budget))
                continue
            mask = self.faces[face]
            new = mask & ~known
            assert not new or new.bit_count() == 1
            load = (ones & mask).bit_count()
            target_values = (targets[face],) if face < self.size else ((1, 0) if budget else (1,))
            for target in target_values:
                missing = target-load
                if missing == 0 or (missing == 1 and new):
                    used = int(face >= self.size and target == 0)
                    stack.append((step+1, known | new, ones | (new if missing else 0), budget-used))


def face_core_words(rows, names, boundary_limit=4):
    """Lift and verify every assignment on the original physical core sites."""
    rows = tuple(rows)
    instance = signed_incidence(rows, tuple(names))
    if instance is None:
        return
    for assignment in FaceCovers(instance.rows, instance.size, boundary_limit).words():
        word = {v: ((assignment >> (col-1) & 1) if col else 0) ^ flip
                for v, (col, flip) in instance.readout.items()}
        assert all(any(word[abs(v)] == int(v > 0) for v in row) for row in rows)
        yield word


def incidence_word_sum(instance, words, weights, prime):
    """Sum all listed component assignments using the activities of every original physical site."""
    pairs = [[1, 1] for _ in range(instance.size+1)]
    for v, (col, flip) in instance.readout.items():
        for bit in (0, 1):
            pairs[col][bit] = pairs[col][bit]*weights[v][bit ^ flip] % prime
    scalar = 0
    for word in words:
        value = pairs[0][0]
        for j, pair in enumerate(pairs[1:]):
            value = value*pair[word >> j & 1] % prime
        scalar = (scalar+value) % prime
    return scalar


def face_core_score(rows, names, weights, prime, boundary_limit=4):
    instance = signed_incidence(tuple(rows), tuple(names))
    if instance is None:
        return 0
    model = FaceCovers(instance.rows, instance.size, boundary_limit)
    return incidence_word_sum(instance, model.words(), weights, prime)


def face_padded_score(rows, weights, prime, boundary_limit=4):
    def evaluate(core, names, received, field):
        return face_core_score(core, names, received, field, boundary_limit)

    return signed_padded_score(rows, weights, prime, evaluate)
