"""Positive cubic SAT on two-coloured triangulations and their triangular refinements."""

from collections import defaultdict
from itertools import combinations


def tile(k):
    if k < 1:
        raise ValueError("expected positive subdivision frequency")
    for i in range(k):
        for j in range(k-i):
            yield i, j, 0, ((i, j), (i+1, j), (i, j+1))
            if i+j < k-1:
                yield i, j, 1, ((i+1, j), (i, j+1), (i+1, j+1))


class Refinement:
    """Keep named fine triangles and indexed rows. Open surfaces omit boundary rows."""

    def __init__(self, faces, white, k):
        self.faces = tuple(map(tuple, faces))
        self.white = set(white)
        self.k = k
        self.sites = []
        clauses = []
        occurrences = defaultdict(list)
        for f, face in enumerate(self.faces):
            def point(i, j):
                return tuple(sorted((v, a) for v, a in zip(face, (k-i-j, i, j)) if a))

            for i, j, down, vertices in tile(k):
                corners = tuple(point(*v) for v in vertices)
                is_white = (f in self.white) ^ bool(down)
                target = clauses if is_white else self.sites
                address = len(target)
                edges = tuple(frozenset(edge) for edge in combinations(corners, 2))
                target.append((f, i, j, down, edges))
                for edge in edges:
                    occurrences[edge].append((is_white, address))
        self.rows = []
        self.labels = []
        for f, i, j, down, edges in clauses:
            if any(len(occurrences[e]) == 1 for e in edges):
                continue
            neighbors = []
            for edge in edges:
                pair = occurrences[edge]
                if len(pair) != 2 or {color for color, _ in pair} != {True, False}:
                    raise ValueError("inconsistent two-coloured edge")
                neighbors.append(next(address for color, address in pair if not color))
            if len(set(neighbors)) != 3:
                raise ValueError("a row has repeated variables")
            self.rows.append(tuple(neighbors))
            self.labels.append((f, i, j, down))

    def loss(self, bits):
        return sum(sum(bits[x] for x in row) != 1 for row in self.rows)

    def phase_word(self, phases):
        return tuple(int((i-j) % 3 == phases[f]) for f, i, j, _, _ in self.sites)

    def layer(self, lo, hi):
        """A cone chart has its central vertex first in each face. Return row indices."""
        return [j for j, (_, a, b, down) in enumerate(self.labels) if lo <= a+b+down <= hi]


def cone(d, k):
    if d < 4 or d % 2:
        raise ValueError("expected an even cone of degree at least four")
    return Refinement([(0, 1+s, 1+(s+1) % d) for s in range(d)], range(1,d,2), k)


def bipyramid(d):
    """Oriented triangulated sphere with a d-gon equator, including square cones."""
    if d < 4 or d % 2:
        raise ValueError("expected even equator")
    faces = [(0, 2+s, 2+(s+1)%d) for s in range(d)]
    faces += [(1, 2+(s+1)%d, 2+s) for s in range(d)]
    return faces, [s for s in range(2*d) if (s % d) % 2 != s//d]


def torus(a, b, shift=0):
    if min(a,b) < 3:
        raise ValueError("expected two periods of length at least three")

    def vertex(i,j):
        wraps, j = divmod(j, b)
        return (i+wraps*shift) % a*b+j

    faces, white = [], []
    for i in range(a):
        for j in range(b):
            p, q, r, s = vertex(i,j), vertex(i+1,j), vertex(i,j+1), vertex(i+1,j+1)
            faces.extend(((p,q,r),(s,r,q)))
            white.append(len(faces)-1)
    return faces, white


def incidence_index(rows):
    incident = defaultdict(list)
    for j, row in enumerate(rows):
        for v in row:
            incident[v].append(j)
    return incident


def propagate(rows, incident, pins, rounds=None):
    """Apply ordinary Boolean exact-one implications. None is a contradiction."""
    bits = dict(pins)
    frontier = set(bits)
    depth = 0
    while frontier and (rounds is None or depth < rounds):
        active = {j for v in frontier for j in incident[v]}
        frontier = set()
        depth += 1
        for j in active:
            row = rows[j]
            ones = sum(bits.get(v,0) for v in row)
            free = [v for v in row if v not in bits]
            if ones > 1 or (not free and not ones):
                return None
            if free and (ones or len(free) == 1):
                for v in free:
                    bits[v] = int(not ones)
                    frontier.add(v)
    return bits


def anonymous_words(rows):
    """Return verified full words, partial seed count, and number of implied triples."""
    rows = tuple(tuple(row) for row in rows)
    if not rows or any(len(set(row)) != 3 or len(row) != 3 for row in rows):
        raise ValueError("expected nonempty proper ternary rows")
    incident = incidence_index(rows)
    if any(len(entries) > 3 for entries in incident.values()):
        raise ValueError("expected at most three occurrences")
    graph = {v: {w for j in js for w in rows[j] if w != v} for v, js in incident.items()}
    old = {tuple(sorted(row)) for row in rows}
    added = []
    for v, neighbors in graph.items():
        for a, b in combinations(sorted(w for w in neighbors if w > v), 2):
            candidate = (v,a,b)
            if b in graph[a] and candidate not in old:
                if propagate(rows, incident, dict.fromkeys(candidate,0), rounds=6) is None:
                    added.append(candidate)
    all_rows = rows + tuple(added)
    incident = incidence_index(all_rows)
    words, partial = [], 0
    for choice in rows[0]:
        bits = propagate(all_rows, incident, {v:int(v==choice) for v in rows[0]})
        if bits is None:
            continue
        if bits.keys() != incident.keys():
            partial += 1
        else:
            assert all(sum(bits[v] for v in row) == 1 for row in rows)
            words.append(frozenset(v for v,bit in bits.items() if bit))
    return words, partial, len(added)
