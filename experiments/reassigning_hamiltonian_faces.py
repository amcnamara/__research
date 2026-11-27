"""Physical matching success with face activities and deterministic optimal relabeling."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod

from selecting_nonseparating_matchings import components, edge, matchings, neighbors


def records(face_boundaries):
    faces = {}
    links = {}
    for label, cycle in enumerate(face_boundaries):
        assert len(set(cycle)) == len(cycle)
        for i, v in enumerate(cycle):
            links.setdefault(v, set()).add(edge(cycle[i - 1], cycle[(i + 1) % len(cycle)]))
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            faces.setdefault(edge(a, b), []).append(label)
    assert all(len(adjacent) == 2 for adjacent in faces.values())
    vertices = set(v for pair in faces for v in pair)
    adjacency = neighbors(faces, vertices)
    assert all(len(adjacency[v]) == 3 for v in vertices)
    assert all(links[v] == {edge(a, b) for a, b in combinations(adjacency[v], 2)}
               for v in vertices)
    assert len(vertices) - len(faces) + len(face_boundaries) == 2
    rows = [(m, components(set(faces) - m, vertices) == 1)
            for m in matchings(adjacency, vertices)]
    return faces, rows


def expand(matching, faces, number, holes):
    terms = Counter({(0,) * number: 1})
    for e in matching:
        following = Counter()
        for exponent, count in terms.items():
            for f in faces[e]:
                if f not in holes:
                    monomial = list(exponent)
                    monomial[f] += 1
                    following[tuple(monomial)] += count
        terms = following
    return terms


def ten_site_obstruction():
    boundaries = [[0,1,4,9,7], [0,1,2,3], [0,3,6,8,7], [1,2,5,4],
                  [2,3,6,5], [7,8,9], [4,5,6,8,9]]
    faces, rows = records(boundaries)
    anchor = (0, 7)
    holes = faces[anchor]
    assert holes == [0, 2]
    vertices = set(range(10))
    for a, b in combinations(vertices, 2):
        left = vertices - {a, b}
        assert components([e for e in faces if left.issuperset(e)], left) == 1
    eligible = [(m, ok) for m, ok in rows if anchor not in m]
    assert Counter(ok for m, ok in eligible) == {True: 4, False: 2}
    good, bad = Counter(), Counter()
    for m, ok in eligible:
        (good if ok else bad).update(expand(m, faces, 7, holes))
    squarefree = tuple(int(i not in holes) for i in range(7))
    assert good == bad + Counter({squarefree: 4})
    midpoint_pair = []
    for plus, minus in ((3, 4), (4, 3)):
        exponent = list(squarefree)
        exponent[plus] += 1
        exponent[minus] -= 1
        midpoint_pair.append(tuple(exponent))
    assert all(bad[monomial] == 1 for monomial in midpoint_pair)
    assert {a for a in bad if a[1] + a[6] == 2} == set(midpoint_pair)
    activities = [0, Fraction(1, 10), 0, 1, 2, 1, Fraction(1, 10)]
    scores = [(prod(sum(activities[f] for f in faces[e]) for e in m), ok)
              for m, ok in eligible]
    assert [y for x, y in scores if x == max(x for x, y in scores)] == [True]
    print("10-site polyhedron: four Hamilton and two bad matchings, sharp optimized success 3/4.")


def prism_fixed_ports():
    k = 6
    boundaries = [[i, (i+1) % k, k+(i+1) % k, k+i] for i in range(k)]
    boundaries += [list(range(k)), list(range(k, 2*k))]
    faces, rows = records(boundaries)
    ports = [(0, 1), (0, 5), (0, 6)]
    exterior = [0, 5, 6]
    # Columns prescribe the matched left rail, right rail and rung, respectively.
    # Coordinates in each vector are S1, S2, S3, S4, bottom face.
    choices = [
        [(2,1,0,-1,-1), (-1,0,1,2,-1), (-2,-1,-1,-2,-2)],
        [(0,0,0,0,-1), (-1,-1,-1,1,0), (-3,1,0,-1,-1)],
        [(-1,-1,1,-1,0), (0,0,0,0,-1), (-1,0,1,-3,-1)],
        [(0,0,0,-1,-1), (-1,0,0,0,-1), (-3,2,1,0,0)],
        [(1,0,-1,-1,-1), (-1,-1,0,1,-1), (-2,0,0,-2,1)],
        [(0,0,0,0,-1), (-1,0,1,2,-1), (-2,-2,-3,-1,-1)],
        [(2,1,0,-1,-1), (0,0,0,0,-1), (-1,-3,-2,-2,-1)],
    ]
    for mask, vectors in enumerate(choices):
        holes = {f for j, f in enumerate(exterior) if mask >> j & 1}
        for port, values in zip(ports, vectors):
            exponents = (0, *values[:4], 0, 0, values[4])
            best = [None, None]
            for m, ok in rows:
                if port not in m:
                    continue
                score = sum(max(exponents[f] for f in faces[e] if f not in holes)
                            for e in m if e != port)
                if best[ok] is None or score > best[ok]:
                    best[ok] = score
            assert best[True] >= best[False] + 1, (mask, port, best)
    print("Hexagonal prism: 21/21 rooted port and exterior hole patterns admit a strict tropical gap.")


if __name__ == '__main__':
    ten_site_obstruction()
    prism_fixed_ports()
