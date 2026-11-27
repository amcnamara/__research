"""Finite controls for coordinate-free barycenters and shared quotient search."""

from itertools import permutations, product
from random import Random


def select(masses):
    n = len(masses)
    if n == 3:
        return next(i for i, a in enumerate(masses) if masses.count(a) == 1)
    odd = [i for i, a in enumerate(masses) if a % 2]
    return odd[0] if len(odd) == 1 else next(i for i in range(n) if i not in odd)


def check_all_labelings():
    checks = 0
    for n, p in ((2, 2), (3, 3), (4, 2)):
        for labels in permutations(range(n)):
            for masses in product(range(p), repeat=n):
                if sum(masses) % p != 1:
                    continue
                total = 0
                for m, a in zip(masses, labels):
                    if p == 2 and m:
                        total ^= a
                    elif p == 3:
                        total = (total + m * a) % 3
                assert labels[select(masses)] == total
                checks += 1
    return checks


def linear_solution(rows, n, p, rng):
    """Reduced echelon solution with random free coordinates."""
    basis = {}
    for coeff, rhs in rows:
        row = [int(k) % p for k in coeff + [rhs]]
        for i in sorted(basis):
            t = row[i]
            if t:
                row = [(a - t * b) % p for a, b in zip(row, basis[i])]
        pivot = next((i for i, a in enumerate(row[:-1]) if a), None)
        if pivot is None:
            if row[-1]:
                return None
            continue
        inv = pow(row[pivot], -1, p)
        basis[pivot] = [a * inv % p for a in row]
    x = [rng.randrange(p) for _ in range(n)]
    for i in sorted(basis, reverse=True):
        row = basis[i]
        x[i] = (row[-1] - sum(row[j] * x[j] for j in range(i + 1, n))) % p
    assert all((sum(a * b for a, b in zip(l, x)) - r) % p == 0 for l, r in rows)
    return x


def table_system(domains, tables):
    indices = []
    n = 0
    for size in domains:
        indices.append(list(range(n, n + size)))
        n += size
    data = []
    for scope, allowed in tables:
        data.append((scope, allowed, list(range(n, n + len(allowed)))))
        n += len(allowed)
    equations = []

    def append(plus, minus, rhs):
        row = [0] * n
        for j in plus:
            row[j] += 1
        for j in minus:
            row[j] -= 1
        equations.append((row, rhs))

    for ids in indices:
        append(ids, [], 1)
    for scope, allowed, ids in data:
        append(ids, [], 1)
        for j, v in enumerate(scope):
            for value, site_id in enumerate(indices[v]):
                append([k for k, t in zip(ids, allowed) if t[j] == value], [site_id], 0)
    return equations, indices, n


def check_mixed_systems():
    rng = Random(67)
    domains = [3, 3, 3, 4, 4, 2]
    checked = feasible = 0
    for j in range(24):
        labels = [rng.sample(range(n), n) for n in domains]
        clean = [
            ((0, 1, 2), [(a, b, c) for a, b, c in product(range(3), repeat=3)
                         if (a + 2 * b - c) % 3 == j % 3]),
            ((1, 2), [(a, (2 * a) % 3) for a in range(3)]),
            ((0, 3, 4, 5), [(a, b, c, t) for a in range(3) for b in range(4)
                             for c in range(4) for t in range(2)
                             if a == j % 3 and b ^ c == 3 * t]),
        ]
        clean += [((0,), [(j % 3,)]), ((0,), [((j + (j % 4 == 0)) % 3,)])]
        if j % 3 == 0:
            clean += [((3,), [(0,)]), ((4,), [(1,)])]
        tables = [(s, [tuple(labels[v][a] for v, a in zip(s, t)) for t in rows]) for s, rows in clean]
        expected = any(all(tuple(x[v] for v in scope) in legal for scope, legal in tables)
                       for x in product(*(range(d) for d in domains)))
        eqs, ids, n = table_system(domains, tables)
        solutions = {p: linear_solution(eqs, n, p, rng) for p in (2, 3)}
        assert all(x is not None for x in solutions.values()) == expected
        if expected:
            x = []
            for size, column in zip(domains, ids):
                vals = solutions[3 if size == 3 else 2]
                x.append(select([vals[i] for i in column]))
            assert all(tuple(x[v] for v in scope) in legal for scope, legal in tables)
            feasible += 1
        checked += 1
    assert 0 < feasible < checked
    return checked, feasible


def check_planar_disks():
    count = 0
    for perm in permutations(range(3)):
        forbidden = [(i, j) for i, j in product(range(3), repeat=2) if perm[i] != j]
        for external in product((0, 1), repeat=6):
            a, b = external[:3], external[3:]
            lifts = sum(sum(a) == sum(b) == 1 and
                        all(a[i] + b[j] + s == 1 for (i, j), s in zip(forbidden, private))
                        for private in product((0, 1), repeat=6))
            legal = sum(a) == sum(b) == 1 and perm[a.index(1)] == b.index(1)
            assert lifts == legal
            count += 1
    return count


def check_quotients():
    rng = Random(71)
    site_labels = [(rng.sample(range(4), 4), rng.sample(range(4), 4)) for _ in range(4)]
    local = []
    # Computers see only these independently relabeled truth tables.
    for lab_a, lab_b in site_labels:
        by_forbidden = {}
        for forbidden in range(4):
            legal = {(lab_a[a], lab_b[b]) for a, b in product(range(4), repeat=2)
                     if (a % 2) + 2 * (b % 2) != forbidden}
            translations = [(u, v) for u, v in product(range(4), repeat=2)
                            if {(a ^ u, b ^ v) for a, b in legal} == legal]
            assert len(legal) == 12 and len(translations) == 4
            # Quotient represented by the least tuple in its translation orbit.
            quotient = {(a, b): min((a ^ u, b ^ v) for u, v in translations)
                        for a, b in product(range(4), repeat=2)}
            by_forbidden[forbidden] = (legal, quotient)
        local.append(by_forbidden)
    # Translation groups are the same for every choice of forbidden class.
    reps = {}
    for x, z in product(range(2), repeat=2):
        for free in product(range(2), repeat=8):
            word = tuple((la[x + 2 * free[2 * i]], lb[z + 2 * free[2 * i + 1]])
                         for i, (la, lb) in enumerate(site_labels))
            image = tuple(tab[0][1][v] for tab, v in zip(local, word))
            if image in reps:
                assert reps[image][0] == (x, z)
                reps[image][2] += 1
            else:
                reps[image] = [(x, z), word, 1]
    assert len(reps) == 4 and all(count == 256 for _, _, count in reps.values())
    no = 0
    for forbidden in product(range(4), repeat=4):
        accepted = {x + 2 * z for (x, z), word, _ in reps.values()
                    if all(v in tab[f][0] for v, tab, f in zip(word, local, forbidden))}
        assert accepted == set(range(4)) - set(forbidden)
        no += not accepted
    assert no == 24
    return 256, no


if __name__ == '__main__':
    print(check_all_labelings(), 'unary barycenters under all symbol permutations')
    n, yes = check_mixed_systems()
    print(n, 'relabelled mixed systems compared with enumeration,', yes, 'solutions extracted')
    print(check_planar_disks(), 'proper exact-one permutation-disk boundaries checked')
    n, no = check_quotients()
    print(n, 'four-site forbidden-row programs projected from 1024 affine words to four images,', no, 'infeasible')
