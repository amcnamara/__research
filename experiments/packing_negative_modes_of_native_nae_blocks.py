"""Check induced principal star/tree modes directly on signed NAE pair matrices."""

from collections import defaultdict
from itertools import combinations
from random import Random


def signed_pair_graph(triples, switches, blocks, rng):
    degree = defaultdict(int)
    edges = {}
    for triple in triples:
        common = rng.choice([-1, 1])
        for v in triple:
            degree[v] += 1
        for v, w in combinations(triple, 2):
            pair = tuple(sorted([v, w]))
            assert pair not in edges
            edges[pair] = (common*switches[v])*(common*switches[w])
    residual = defaultdict(dict)
    for (v, w), sign in edges.items():
        if blocks[v] != blocks[w]:
            residual[v][w] = residual[w][v] = sign
    return degree, residual


def shell_graph(q=17):
    # A three-term-progression-free slope set excludes Berge triangles.
    slopes = (0, 1, 3, 4)
    assert all((a+c-2*b) % q for a, b, c in
               ((a, b, c) for a in slopes for b in slopes for c in slopes if a != c))
    triples = [(x, q+(x+a)%q, 2*q+(x+2*a)%q) for x in range(q) for a in slopes]
    return triples, 3*q


def check_stars():
    rng = Random(28001)
    triples, sites = shell_graph()
    hosts = [[trip for trip in triples if v in trip] for v in range(sites)]
    checked = packings = 0
    for blocks in ([v//17 for v in range(sites)], [int(v >= 34) for v in range(sites)],
                   [v//3 for v in range(sites)], list(range(sites))):
        for _ in range(3):
            switches = [rng.choice([-1, 1]) for _ in range(sites)]
            degree, residual = signed_pair_graph(triples, switches, blocks, rng)
            assert set(degree.values()) == {4}
            chosen = []
            for v in range(sites):
                leaves = [min(w for w in trip if blocks[w] != blocks[v]) for trip in hosts[v]]
                assert all(k not in residual[j] for j, k in combinations(leaves, 2))
                # R has entries sign/4. (2, -sign, ...) is its exact local
                # eigenvector at -1/2 for each four-leaf star.
                u = {v: 2, **{w: -residual[v][w] for w in leaves}}
                for j, x in u.items():
                    assert sum(residual[j].get(k, 0)*y for k, y in u.items()) == -2*x
                if all(not set(u).intersection(prev)
                       and not any(residual[j].keys() & prev.keys() for j in u)
                       for prev in chosen):
                    chosen.append(u)
                checked += 1
            assert len(chosen) >= 2
            packings += len(chosen)
    return checked, packings


def check_radial():
    rng = Random(28002)
    d, height = 5, 3
    triples, count, old = [], 1, [0]
    descendants = defaultdict(list)
    for _ in range(height+1):
        new = []
        for v in old:
            for _ in range(d - int(v != 0)):
                child, sibling = count, count+1
                triples.append((v, child, sibling))
                descendants[v].append(child)
                count += 2
                new += [child, sibling]
        old = new
    switches = [rng.choice([-1, 1]) for _ in range(count)]
    degree, residual = signed_pair_graph(triples, switches, list(range(count)), rng)
    levels = [[0]]
    for _ in range(height):
        levels += [[w for v in levels[-1] for w in descendants[v][:d-1]]]
    controls = 0
    for j, left in enumerate(levels):
        for k, right in enumerate(levels):
            action = [sum(residual[v].get(w, 0)*switches[w]*switches[v] for w in right)
                      for v in left]
            assert set(degree[v] for v in left) == {d}
            external = d-1 if k == j+1 else int(k == j-1)
            assert set(action) == {external}
            # Radial orthogonal coordinates remove the level-size factor.
            if abs(j-k) == 1:
                assert sum(action)**2 == (d-1)*len(left)*len(right)
            controls += 1
    return controls


if __name__ == '__main__':
    stars, packing = check_stars()
    radial = check_radial()
    print(f"{stars} exact signed principal stars, {packing} packed negative directions, "
          f"{radial} induced radial matrix entries")
