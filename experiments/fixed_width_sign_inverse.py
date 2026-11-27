"""Exhaust small signed cube witnesses, outside forcing, and random-covector identities."""
from itertools import combinations, product
from random import Random


def accepted(cnf, word):
    return all(any(word[j] == bit for j, bit in clause) for clause in cnf)


def maximal_cubes(cnf, n):
    def contained(cube):
        return all(any(cube[j] == bit for j, bit in clause) for clause in cnf)
    out = []
    for cube in product((-1, 0, 1), repeat=n):
        if not contained(cube):
            continue
        if any(contained(cube[:j] + (-1,) + cube[j + 1:]) for j in range(n) if cube[j] != -1):
            continue
        out.append(cube)
    return out


def witnesses(cnf, cube):
    ret = {}
    for v, val in enumerate(cube):
        if val == -1:
            continue
        ret[v] = next(clause for clause in cnf if (v, val) in clause and
                      all(j == v or cube[j] != bit for j, bit in clause))
    return ret


def assignments(cube):
    return product(*[(0, 1) if val == -1 else (val,) for val in cube])


def clause_controls(rng):
    cases = forced_checks = 0
    n = 5
    terms = [tuple(zip(ids, pat)) for k in (1, 2, 3) for ids in combinations(range(n), k)
             for pat in product(range(2), repeat=k)]
    for _ in range(140):
        cnf = rng.sample(terms, rng.randrange(1, 8))
        cubes = maximal_cubes(cnf, n)
        points = set(product((0, 1), repeat=n))
        assert {w for w in points if accepted(cnf, w)} == set().union(*(set(assignments(c)) for c in cubes))
        for cube in cubes:
            clauses = witnesses(cnf, cube)
            for bits in range(1, 1 << n):
                body = [j for j in range(n) if bits >> j & 1]
                if any(j != v and j in body for v in body if v in clauses
                       for j, _ in clauses[v]):
                    continue
                outside = [j for j in range(n) if j not in body]
                zlist = list(assignments(tuple(cube[j] for j in outside)))
                forcings = dict.fromkeys((v for v in body if cube[v] != -1), 0)
                q = {tuple(x) for x in assignments(tuple(cube[j] for j in body))}
                for z in zlist:
                    actual = {tuple(w[j] for j in body) for w in points
                              if tuple(w[j] for j in outside) == z and accepted(cnf, w)}
                    assert q <= actual
                    for v in forcings:
                        if len({w[body.index(v)] for w in actual}) == 1:
                            forcings[v] += 1
                for v, total in forcings.items():
                    assert total * (1 << (len(clauses[v]) - 1)) >= len(zlist)
                    forced_checks += 1
                cases += 1
    return cases, forced_checks


def covector_controls():
    counts = evaluations = 0
    n = 3
    all_words = list(product((0, 1), repeat=n))
    for table in range(1, 1 << (1 << n)):
        rows = [w for i, w in enumerate(all_words) if table >> i & 1]
        forced = {i for i in range(n) if len({w[i] for w in rows}) == 1}
        for q in product((-1, 0, 1), repeat=n):
            if not set(assignments(q)) <= set(rows):
                continue
            specs = [(1, 2) if q[i] == -1 else ((1 << q[i], 3) if i in forced else (1 << q[i],))
                     for i in range(n)]
            for covectors in product(*specs):
                assert sum(all(l >> b & 1 for l, b in zip(covectors, w)) for w in rows) % 2 == 1
                evaluations += 1
            counts += 1
    return counts, evaluations


def facet_search(rng):
    count = 0
    for _ in range(75):
        n = 7
        edges = rng.sample(list(combinations(range(n), 3)), rng.randrange(1, 11))
        def independent(s):
            return not any(set(e) <= s for e in edges)
        facets = [s for k in range(n + 1) for seq in combinations(range(n), k)
                  if independent(s := set(seq)) and all(not independent(s | {i}) for i in set(range(n)) - s)]
        for _ in range(12):
            plus, minus = set(), set()
            for i in range(n):
                bit = rng.randrange(5)
                if bit == 0:
                    minus.add(i)
                if bit == 1:
                    plus.add(i)
            lists = [[set(e) - {i} for e in edges if i in e] for i in minus]
            by_edges = any(not (s := plus.union(*choices)) & minus and independent(s)
                           for choices in product(*lists))
            assert by_edges == any(plus <= f and not f & minus for f in facets)
            count += 1
    return count


if __name__ == '__main__':
    rng = Random(320667)
    print('signed cubes and individual outside forcing bounds', clause_controls(rng))
    print('contained cubes and covector evaluations', covector_controls())
    print('facet packing witness searches', facet_search(rng))
