"""Check rooted minors and explicit decompositions of the reference-fixed square compiler."""

from collections import Counter
from functools import cache
from itertools import combinations
from random import Random


CELLS = tuple(range(9))
CONTEXTS = (*[CELLS[3*i:3*i+3] for i in range(3)],
            *[CELLS[i::3] for i in range(3)])
ORDER = (0, 1, 3, 4, 2, 5, 6, 7, 8)


def edge(u, v):
    return min(u, v), max(u, v)


def clique(sites):
    return {edge(i, j) for i, j in combinations(sites, 2)}


def rook_bags():
    edges = set().union(*(clique(context) for context in CONTEXTS))
    original = {v: {w for w in CELLS if edge(v, w) in edges} for v in CELLS}

    def filled_neighbors(v, removed):
        found = {v}
        pending = [v]
        while pending:
            for w in original[pending.pop()] - found:
                found.add(w)
                if w in removed:
                    pending.append(w)
        return found - removed - {v}

    @cache
    def width(removed):
        return min((max(len(filled_neighbors(v, removed)), width(removed | {v}))
                    for v in CELLS if v not in removed), default=-1)

    assert width(frozenset()) == 5
    for removed, allowed in (({0}, {4, 5, 7, 8}), ({0, 4}, {8}), ({0, 4, 8}, set())):
        assert {v for v in CELLS if v not in removed
                and len(filled_neighbors(v, removed)) <= 4} == allowed
    bags = {v: {v} | filled_neighbors(v, set(ORDER[:i])) for i, v in enumerate(ORDER)}
    assert max(map(len, bags.values())) == 6
    path_order = (0, 1, 2, 3, 4, 6, 5, 7, 8)
    path_bags = []
    for i, v in enumerate(path_order):
        future = set(path_order[i:])
        path_bags.append({u for u in path_order[:i] if original[u] & future} | {v})
    assert max(map(len, path_bags)) == 6
    assert all(any(set(context) <= bag for bag in path_bags) for context in CONTEXTS)
    return bags


def check_instance(clauses, shuffle, square_bags):
    old = set().union(*map(set, clauses))
    assert old == set(range(len(old))) and len(old) <= 10
    next_id = len(old)
    bags = [old]
    parents = [-1]
    residual = set()
    torso = set()
    target = {v: v for v in old}
    rng = Random(1401)
    witnesses = 0
    for clause in clauses:
        square = tuple(range(next_id, next_id + 9))
        next_id += 9
        target.update((v, v) for v in square)
        base = {}
        for q in reversed(ORDER):
            later = [v for v in ORDER if v in square_bags[q] - {q}]
            parent = base[later[0]] if later else 0
            base[q] = len(bags)
            parents.append(parent)
            bags.append(set(clause) | {square[v] for v in square_bags[q]})
        for context in CONTEXTS:
            six = (*clause, *(square[q] for q in context))
            torso.update(clique(six))
            root = base[next(v for v in ORDER if v in context)]
            assert set(six) <= bags[root]
            paths = []
            for row in range(4):
                ports = list(six)
                if shuffle:
                    rng.shuffle(ports)
                if row == 0:
                    direct_pair = set(ports[:2])
                a, b, c, d, e, f = ports
                path = tuple(range(next_id, next_id + 7))
                next_id += 7
                s1, h1, s2, h2, s3, h3, s4 = path
                scopes = ((a, b, s1), (s1, h1), (h1, c, s2), (s2, h2),
                          (h2, d, s3), (s3, h3), (h3, e, s4), (s4, f))
                local = set().union(*(clique(scope) for scope in scopes))
                residual.update(local)
                assert all(edge(p, q) in local for p, q in zip(path, path[1:]))
                assert all(any(edge(p, q) in local for q in path) for p in ports)
                if not shuffle:
                    assert {edge(a, b), edge(a, s1), edge(b, s1),
                            edge(s1, h1), edge(h1, c)} <= set().union(
                                *(clique(scope) for scope in scopes[:3]))
                    witnesses += 1
                parent = root
                for u, v in zip(path, path[1:]):
                    parents.append(parent)
                    parent = len(bags)
                    bags.append(set(six) | {u, v})
                paths.append(path)
            for representative, path in zip(sorted(set(six) - direct_pair), paths):
                target.update((v, representative) for v in path)
    contracted = {edge(target[u], target[v]) for u, v in residual if target[u] != target[v]}
    assert contracted == torso
    covered = set()
    visits, links = Counter(), Counter()
    for i, bag in enumerate(bags):
        visits.update(bag)
        if i:
            assert 0 <= parents[i] < i
            links.update(bag & bags[parents[i]])
        covered.update(clique(bag))
    assert residual <= covered
    assert all(links[v] + 1 == count for v, count in visits.items())
    assert max(map(len, bags)) - 1 == max(8, len(old) - 1)
    return len(paths) * len(CONTEXTS) * len(clauses), witnesses, len(bags)


def main():
    square_bags = rook_bags()
    # Construct a source with primal graph K10 using triples covering all pairs.
    large = []
    missing = clique(range(10))
    while missing:
        triple = max(combinations(range(10), 3), key=lambda c: len(clique(c) & missing))
        large.append(triple)
        missing -= clique(triple)
    totals = [0, 0, 0]
    for clauses in ([tuple(range(3))], large):
        for shuffle in (False, True):
            counts = check_instance(clauses, shuffle, square_bags)
            totals = [a + b for a, b in zip(totals, counts)]
    print(f"Rook treewidth 5; {totals[0]} private paths contracted, "
          f"{totals[1]} three-test witnesses, {totals[2]} decomposition bags checked")


if __name__ == "__main__":
    main()
