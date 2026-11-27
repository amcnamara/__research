"""Exact signed-switch counting with projected prefix Gram bases."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random


def reduce_equations(rows):
    """Canonical binary RREF of (row mask, affine right side), or None."""
    pivots = {}
    for mask, rhs in rows:
        for bit in sorted(pivots, reverse=True):
            if mask & (1 << bit):
                row, value = pivots[bit]
                mask ^= row
                rhs ^= value
        if not mask:
            if rhs:
                return None
            continue
        bit = mask.bit_length() - 1
        for old, (row, value) in pivots.items():
            if row & (1 << bit):
                pivots[old] = (row ^ mask, value ^ rhs)
        pivots[bit] = (mask, rhs)
    return tuple(pivots[k] for k in sorted(pivots, reverse=True))


def future_flips(guards, sites):
    """Return a basis of the kernel of every remaining unsigned row."""
    portions = [1 << i for i in range(sites)]
    for poles in guards:
        for rows in poles:
            for mask, _ in rows:
                parts = [part for part in portions if part & mask]
                if len(parts) == 2:
                    for part in parts:
                        portions.remove(part)
                    portions.append(parts[0] | parts[1])
    return tuple(portions)


def project(system, flips):
    """Project a consistent indicator, yielding its scale and normalized support."""
    pivots = {}
    retained = []
    for mask, rhs in system:
        signature = sum(((mask & f).bit_count() % 2) << j
                        for j, f in enumerate(flips))
        while signature:
            pivot = signature.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = (signature, mask, rhs)
                break
            other, row, value = pivots[pivot]
            signature ^= other
            mask ^= row
            rhs ^= value
        else:
            retained.append((mask, rhs))
    return Fraction(1, 1 << len(pivots)), reduce_equations(retained)


@lru_cache(maxsize=8192)
def inner(first, second):
    combined = reduce_equations(first + second)
    return Fraction(0) if combined is None else Fraction(1, 1 << len(combined))


def solve(matrix, vec):
    """Solve an invertible Gram system over the rationals."""
    rows = [list(row) + [value] for row, value in zip(matrix, vec)]
    for col in range(len(rows)):
        pivot = next(i for i in range(col, len(rows)) if rows[i][col])
        rows[pivot], rows[col] = rows[col], rows[pivot]
        scale = rows[col][col]
        rows[col] = [value / scale for value in rows[col]]
        for i, row in enumerate(rows):
            if i != col and row[col]:
                rows[i] = [v - row[col] * p for v, p in zip(row, rows[col])]
    return [row[-1] for row in rows]


def compress(candidates):
    """Each candidate carries an actual representative and a sum coefficient."""
    systems, paths, weights, gram = [], [], [], []
    for system, path, weight in candidates:
        overlaps = [inner(system, other) for other in systems]
        coefficients = solve(gram, overlaps)
        norm = inner(system, system)
        if norm == sum(c * v for c, v in zip(coefficients, overlaps)):
            for i, c in enumerate(coefficients):
                weights[i] += weight * c
        else:
            for i in range(len(gram)):
                gram[i].append(overlaps[i])
            gram.append(overlaps + [norm])
            systems.append(system)
            paths.append(path)
            weights.append(weight)
    return list(zip(systems, paths, weights))


def count_extensions(guards, sites, pinned=(), only_retire=False):
    """Return number of pairs, a feasible left representative, and rank profile."""
    basis = [((), (), Fraction(1))]
    ranks = [1]
    for i, poles in enumerate(guards):
        flips = future_flips(guards[i + 1:], sites)
        if only_retire:
            flips = [mask for mask in flips if mask.bit_count() == 1]
        candidates = []
        for old, path, coefficient in basis:
            for bit in ([pinned[i]] if i < len(pinned) else range(2)):
                child = reduce_equations(old + poles[bit])
                if child is not None:
                    scale, projected = project(child, flips)
                    candidates.append((projected, path + (bit,), coefficient * scale))
        basis = compress(candidates)
        ranks.append(len(basis))
    total = sum((1 << sites) * weight * inner(system, ())
                for system, _, weight in basis)
    assert total == int(total)
    return int(total), basis[0][1] if basis else None, ranks


def edge(u, v, sign=0):
    assert u != v
    return ((1 << u) | (1 << v), sign)


def accepts(guards, left, right):
    return all((mask & right).bit_count() % 2 == rhs
               for poles, bit in zip(guards, left) for mask, rhs in poles[bit])


def brute_control():
    rng = Random(679103)
    queries = inconsistent = 0
    for trial in range(30):
        sites = rng.randint(3, 6)
        guards = []
        for _ in range(rng.randint(2, 5)):
            poles = []
            for _ in range(2):
                rows = tuple(edge(*rng.sample(range(sites), 2), rng.randrange(2))
                             for _ in range(rng.randint(0, 3)))
                poles.append(rows)
            guards.append(poles)
        counts = {a: sum(accepts(guards, a, y) for y in range(1 << sites))
                  for a in product(range(2), repeat=len(guards))}
        for depth in range(len(guards) + 1):
            for prefix in product(range(2), repeat=depth):
                count, path, _ = count_extensions(guards, sites, prefix)
                assert count == sum(n for a, n in counts.items() if a[:depth] == prefix)
                assert (path is None) == (count == 0)
                if path is not None:
                    assert path[:depth] == prefix and counts[path]
                else:
                    inconsistent += 1
                queries += 1
    assert inconsistent > 0
    return queries, inconsistent


def square_control():
    edges = list(combinations(range(4), 2))
    guards = [[[], []] for _ in range(4)]
    for j, (u, v) in enumerate(edges):
        a, b, c, d = range(4*j, 4*j+4)
        guards[u][0].append(edge(a, b))
        guards[u][1].append(edge(c, d))
        guards[v][0].append(edge(a, c))
        guards[v][1].append(edge(b, d))
    guards = [tuple(map(tuple, poles)) for poles in guards]
    count, _, projected = count_extensions(guards, 24)
    _, _, raw = count_extensions(guards, 24, only_retire=True)
    assert count == 2**4 * 4**len(edges)
    assert projected == [1] * 5 and raw == [1, 2, 4, 8, 1]
    for left in product(range(2), repeat=4):
        assert count_extensions(guards, 24, left)[0] == 4**len(edges)
    return raw, projected


def clause_true(clause, word):
    """Signed literals given by (site, negation bit)."""
    return any(((word >> i) & 1) ^ negative for i, negative in clause)


def forbid(word, n=3):
    return tuple((i, (word >> i) & 1) for i in range(n))


def gadget_controls():
    triangle_rows = [(0, 1, 0), (1, 2, 0), (2, 0, 1)]
    tests = 0
    for activation in range(8):
        gate = raw = 0
        for word in range(8):
            active_errors = raw_failures = 0
            for i, (u, v, sign) in enumerate(triangle_rows):
                active = (activation >> i) & 1
                left = (word >> u) & 1
                right = ((word >> v) & 1) ^ sign
                active_errors += active and (left != right)
                raw_failures += active + left + right == 2
            gate += not active_errors
            raw += not raw_failures
            tests += 1
        assert gate == (0 if activation == 7 else 2**(3-activation.bit_count()))
        assert (raw > 0) == (activation != 7)
    pins = [forbid(word) for word in range(1, 8)]
    xor = [forbid(word) for word in range(8) if word.bit_count() % 2]
    for word in range(8):
        assert all(clause_true(c, word) for c in pins) == (word == 0)
        assert all(clause_true(c, word) for c in xor) == (word.bit_count() % 2 == 0)
    # Two padded implications and a separate uniquely zero pad triple per implication.
    equals = [((0, 1), (1, 0), (2, 0)), ((1, 1), (0, 0), (5, 0))]
    equals.extend(tuple((i+shift, neg) for i, neg in c)
                  for shift in (2, 5) for c in pins)
    for value in range(4):
        assert sum(all(clause_true(c, value | (w << 2)) for c in equals)
                   for w in range(64)) == (value in (0, 3))
    return tests


def isolation_control():
    # A single raw Not-2 block has five satisfying three-site words. Affine hashes
    # pick an arbitrary linear form and an independent offset in every output bit.
    size = 3
    words = [w for w in range(1 << size) if w.bit_count() != 2]
    j = (len(words)-1).bit_length() + 1
    masks = [(mask, sign) for mask in range(1 << size) for sign in range(2)]
    survivor_sets = [{w for w in words if (w & mask).bit_count() % 2 == sign}
                     for mask, sign in masks]
    isolated = total = 0
    for selections in product(survivor_sets, repeat=j):
        survivors = set.intersection(*selections)
        isolated += len(survivors) == 1
        total += 1
    assert Fraction(isolated, total) >= Fraction(1, 8)
    return isolated, total


if __name__ == '__main__':
    queries, inconsistent = brute_control()
    raw, projected = square_control()
    tested = gadget_controls()
    isolated, total = isolation_control()
    print(f'{queries} exhaustive prefix counts, including {inconsistent} empty prefixes')
    print(f'K4 crossing squares: raw widths {raw}, projected widths {projected}')
    print(f'{tested} signed-triangle words; XOR, pins and unique padded equalities')
    print(f'{isolated}/{total} affine hashes isolate the five-word raw witness set')
