"""Exact controls for the clause-parity heat bath and its expander example."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product


def parity(bits):
    return bits.bit_count() % 2


def project(word, sites):
    return sum(((word >> site) & 1) << j for j, site in enumerate(sites))


def row_options(word, clause, bias):
    sites, forbidden = clause
    truth = project(word, sites) ^ forbidden
    if not truth:
        return [((0, 0), Fraction(1))]
    options = [((0, 0), bias)]
    for local in range(1, 8):
        if parity(local & truth):
            row = sum(1 << site for j, site in enumerate(sites) if local & (1 << j))
            rhs = 1 ^ parity(local & forbidden)
            options.append(((row, rhs), (1 - bias) / 4))
    assert len(options) == 5
    return options


def affine_fibre(rows, width):
    """Enumerate by free bits after elimination, including redundant equalities."""
    basis = {}
    for row, rhs in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = (row ^ (1 << pivot), rhs)
                break
            tail, old_rhs = basis[pivot]
            row ^= (1 << pivot) | tail
            rhs ^= old_rhs
        else:
            assert not rhs
    free = sorted(set(range(width)) - basis.keys())
    for index in range(1 << len(free)):
        word = sum(((index >> j) & 1) << site for j, site in enumerate(free))
        for pivot, (tail, rhs) in sorted(basis.items()):
            word |= (parity(word & tail) ^ rhs) << pivot
        yield word


def check_update():
    width = 4
    clauses = [((0, 1, 2), 5), ((3, 1, 2), 2), ((3, 2, 0), 7)]
    words = range(1 << width)
    truth = [[project(x, sites) ^ forbidden for sites, forbidden in clauses] for x in words]
    histories = 0
    for bias in [Fraction(1, 3), Fraction(2, 3)]:
        kernel = [[Fraction(0) for _ in words] for _ in words]
        weights = [bias ** truth[x].count(0) for x in words]
        for x in words:
            survival = [Fraction(0) for _ in words]
            for history in product(*(row_options(x, c, bias) for c in clauses)):
                rows, probs = zip(*history)
                mass = Fraction(1)
                for prob in probs:
                    mass *= prob
                fibre = list(affine_fibre(rows, width))
                brute = {y for y in words if all(parity(row & y) == rhs for row, rhs in rows)}
                assert x in fibre and len(fibre) == len(brute) and set(fibre) == brute
                for y in fibre:
                    survival[y] += mass
                    kernel[x][y] += mass / len(fibre)
                histories += 1
            assert sum(kernel[x]) == 1 and min(kernel[x]) > 0
            for y in words:
                lost = sum(bool(t) and not u for t, u in zip(truth[x], truth[y]))
                changed = sum(bool(t and u) and t != u for t, u in zip(truth[x], truth[y]))
                assert survival[y] == bias ** lost * ((1 + bias) / 2) ** changed
        assert all(weights[x] * kernel[x][y] == weights[y] * kernel[y][x]
                   for x in words for y in words)
    return histories


def check_packet():
    # The ordered first two bits are u,v; each unequal corner is forbidden
    # for either value of the dummy, once across the four printed clauses.
    corners = [data | (dummy << 2) for data in (1, 2) for dummy in (0, 1)]
    count = 0
    for old in range(8):
        assert corners.count(old) == int((old & 3) in (1, 2))
        for new_data in range(4):
            if old & 3 == new_data:
                continue
            killing_clauses = 0
            for corner in corners:
                old_truth = old ^ corner
                extensions = [new_data ^ corner, (new_data | 4) ^ corner]
                available = {s for s in range(1, 8) if parity(s & old_truth)}
                killers = {s for s in available if all(not parity(t & s) for t in extensions)}
                assert all(s < 4 for s in killers)
                killing_clauses += bool(killers)
            assert killing_clauses >= 2
            count += 1
    return count


def directional_parts(direction):
    unseen = set(range(1, 8))
    parts = []
    while unseen:
        first = min(unseen)
        part = {first, first ^ direction} - {0}
        unseen.difference_update(part)
        parts.append(part)
    return parts


def check_directional():
    bias = Fraction(1, 3)
    cases = 0
    for direction in range(8):
        parts = directional_parts(direction)
        assert sorted(t for part in parts for t in part) == list(range(1, 8))
        assert sorted(map(len, parts)) == ([1, 2, 2, 2] if direction else [1] * 7)
        for old in range(8):
            mass = bias + sum(1 - bias for part in parts if old in part)
            partner = old ^ direction
            shared = bias + sum(1 - bias for part in parts if old in part and partner in part)
            assert shared / mass == (bias if old and not partner else 1)
            cases += 1

    # Three data sites, one dummy per edge. Sum the actual two-point label
    # constraints over all new words, keeping each starting dummy pattern.
    edges = [(0, 1), (1, 2), (2, 0)]
    for old_dummy in range(8):
        for bonds in range(8):
            extensions = [0] * 8
            for new_word in range(64):
                allowed = True
                for e, (u, v) in enumerate(edges):
                    if bonds & (1 << e):
                        sites = (u, v, 3 + e)
                        old = project(old_dummy << 3, sites)
                        new = project(new_word, sites)
                        for corner in (1, 2, 5, 6):
                            label = next(part for part in directional_parts(7) if old ^ corner in part)
                            assert (new ^ corner in label) == (new in (old, old ^ 7))
                            allowed &= new ^ corner in label
                if allowed:
                    extensions[new_word & 7] += 1
            for data in range(8):
                compatible = all(not bonds & (1 << e) or project(data, edge) in (0, 3)
                                 for e, edge in enumerate(edges))
                assert extensions[data] == (1 << (3 - bonds.bit_count()) if compatible else 0)
                assert extensions[data] == extensions[data ^ 7]
            cases += 1
    return cases


def check_formula():
    # The small complete graph has second largest eigenvalue -1, so its cuts
    # exercise all density bounds, albeit without the large-D bottleneck rate.
    n = 12
    degree = n - 1
    repeats = 10  # 7*repeats > 6*degree
    triples = [tuple(range(i, i + 3)) for i in range(0, n, 3)]
    edges = list(combinations(range(n), 2))
    full = (1 << n) - 1
    cuts = [sum(project(word, edge) in (1, 2) for edge in edges) for word in range(full + 1)]
    energy = [cuts[word] + repeats * sum(project(word, triple) == 0 for triple in triples)
              for word in range(full + 1)]
    total = 4 * len(edges) + repeats * len(triples)
    for word in range(full + 1):
        size = word.bit_count()
        assert cuts[word] == size * (n - size)
        assert 8 * energy[word] >= degree * (n - size)
        assert 3 * (energy[word] - energy[full ^ word]) >= repeats * (n - 4 * size)
        assert 3 * energy[full ^ word] <= (3 * degree + repeats) * size
        if 32 * size <= n:
            assert 8 * energy[word] > total > 8 * energy[full ^ word]
    # Proof constants for the fixed degree in the infinite family.
    degree = 65538
    repeats = 7 * degree // 8
    delta = Fraction(1, 32)
    assert 7 * repeats > 6 * degree
    assert Fraction(19, 20) * (1 - delta) * degree - repeats >= Fraction(degree, 32)
    assert degree * delta / 64 > 2 and degree * delta / 16 > 2
    assert 8 * (degree + Fraction(repeats, 3)) * delta < 2 * degree + Fraction(repeats, 3)
    assert Fraction(19 * degree, 120) >= Fraction(degree, 8) and Fraction(repeats, 5) >= Fraction(degree, 8)
    return len(energy)


def check_component_preparation():
    # A sparse cycle has both incompatible and separated defect components.
    n = 9
    all_sites = (1 << n) - 1
    edges = [(i, (i + 1) % n) for i in range(n)]
    triples = [tuple(range(i, i + 3)) for i in range(0, n, 3)]
    neighbours = [1 << i for i in range(n)]
    for u, v in edges + [pair for triple in triples for pair in combinations(triple, 2)]:
        neighbours[u] |= 1 << v
        neighbours[v] |= 1 << u

    @cache
    def closed(mask):
        result = mask
        for i in range(n):
            if mask & (1 << i):
                result |= neighbours[i]
        return result

    @cache
    def components(mask):
        if not mask:
            return ()
        first = mask & -mask
        while closed(first) & mask != first:
            first = closed(first) & mask
        return (first,) + components(mask ^ first)

    def energy(mask):
        return (sum(project(mask, edge) in (1, 2) for edge in edges)
                + 3 * sum(project(mask, triple) == 7 for triple in triples))

    bias = Fraction(2, 5)
    weights = [bias ** energy(mask) for mask in range(1 << n)]
    for mask in range(1 << n):
        assert energy(mask) == sum(energy(c) for c in components(mask))
    checked = 0
    for cap in (1, 2, n):
        def allowed(mask):
            return all(c.bit_count() <= cap for c in components(mask))

        @cache
        def partition(residual):
            return sum(weights[b] for b in range(1 << n) if not (b & ~residual) and allowed(b))

        def choices(residual):
            v = residual & -residual
            yield 0, residual ^ v, partition(residual ^ v)
            for c in range(1, 1 << n):
                if c & v and not c & ~residual and c.bit_count() <= cap and components(c) == (c,):
                    next_host = residual & ~closed(c)
                    yield c, next_host, weights[c] * partition(next_host)

        paths = {}

        def visit(residual, occupied, history_prob):
            if not residual:
                assert occupied not in paths
                paths[occupied] = history_prob
                return
            remaining_mass = Fraction(0)
            for c, next_host, mass in choices(residual):
                remaining_mass += mass
                visit(next_host, occupied | c, history_prob * mass / partition(residual))
            assert remaining_mass == partition(residual)

        visit(all_sites, 0, Fraction(1))
        assert sum(paths.values()) == 1
        for b in range(1 << n):
            assert paths.get(b, 0) == (weights[b] / partition(all_sites) if allowed(b) else 0)
        # Squared coherent overlap with the full target is the retained mass.
        assert sum(weights[b] for b in paths) == partition(all_sites)
        checked += len(paths)
    return checked


if __name__ == '__main__':
    print(f'{check_update()} parity-row histories with exact balance and survival')
    print(f'{check_packet()} data changes excluded independently of both future dummy values')
    print(f'{check_directional()} prescribed-direction and retained-bond controls')
    print(f'{check_formula()} data words checked against the field and cut bounds')
    print(f'{check_component_preparation()} unique component histories across three truncation sizes')
