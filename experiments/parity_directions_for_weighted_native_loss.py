"""Exact controls for finding parity directions with a native loss allowance."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


def reduce_form(mask, rhs, basis):
    for pivot in sorted(basis, reverse=True):
        if (mask >> pivot) & 1:
            old, value = basis[pivot]
            mask, rhs = mask ^ old, rhs ^ value
    return mask, rhs


def insert(mask, rhs, basis):
    mask, rhs = reduce_form(mask, rhs, basis)
    if mask:
        basis[mask.bit_length()-1] = mask, rhs
        return True
    return not rhs


def residual(event, basis):
    independent = {}
    for mask, rhs in event:
        mask, rhs = reduce_form(mask, rhs, basis)
        if not insert(mask, rhs, independent):
            return None
    return tuple(independent.values())


def expected(rows, basis):
    score = F(0)
    for event, wt in rows:
        rem = residual(event, basis)
        if rem is not None:
            score += F(wt, 2 ** len(rem))
    return score


def complete(rows, dim, seed, values):
    basis = {}
    for mask, rhs in zip(seed, values, strict=True):
        assert insert(mask, rhs, basis)
    while True:
        old_rank = len(basis)
        for event, _ in rows:
            rem = residual(event, basis)
            if rem == ():
                return None
            if rem is not None and len(rem) == 1:
                mask, rhs = rem[0]
                assert insert(mask, 1 ^ rhs, basis)
        if len(basis) == old_rank:
            break
    start = expected(rows, basis)
    for j in range(dim):
        options = []
        for bit in (0, 1):
            trial = basis.copy()
            if insert(1 << j, bit, trial):
                options.append((expected(rows, trial), bit, trial))
        basis = min(options, key=lambda t: (t[0], t[1]))[2]
    word = sum(reduce_form(1 << j, 0, basis)[1] << j for j in range(dim))
    actual = sum(wt for event, wt in rows
                 if all(((word & mask).bit_count() % 2) == rhs for mask, rhs in event))
    assert actual == expected(rows, basis) <= start
    return actual, start


def probability_test():
    # Two useful directions in the eight heavy rows. The light planes use
    # fresh independent pairs. All failure events avoid the zero witness.
    dim = 12
    rows = []
    for i in range(8):
        a, b = 1 << (i % 2), 1 << (2+i % 6)
        rows.append((((a, 1 if i % 3 else 0), (b, 1)), 9))
    rows += [((((1 << 8), 0), ((1 << 9), 1)), 1),
             ((((1 << 10), 1), ((1 << 11), 0)), 2)]
    eps_mass, outlier_mass, k = 12, 3, 2
    passes = set()

    @lru_cache(None)
    def visit(seed):
        span = {0}
        for mask in seed:
            span |= {x ^ mask for x in span}
        missed = []
        for ((a, _), (b, _)), wt in rows:
            directions = (a, b, a ^ b)
            if not any(v in span for v in directions):
                missed.append((directions, wt))
        mass = sum(wt for _, wt in missed)
        if mass <= eps_mass:
            passes.add(seed)
            best = min(result[0] for values in product((0, 1), repeat=len(seed))
                       if (result := complete(rows, dim, seed, values)) is not None)
            assert best <= F(eps_mass, 4)
            return F(1)
        if len(seed) == k:
            return F(0)
        return sum(F(wt, 3*mass) * visit(tuple(sorted((*seed, v))))
                   for directions, wt in missed for v in directions)

    prob = visit(())
    lower = ((1 - F(outlier_mass, eps_mass)) / 3) ** k
    assert prob >= lower > 0
    print(f"Exact weighted sampling success {prob}, theorem bound {lower}; "
          f"verified terminal direction sets: {len(passes)}.")


def row_passes(values):
    return len(set(values)) > 1


def suite():
    probability_test()
    masks = [b for b in product((0, 1), repeat=4) if sum(b) % 2 and not b[0]]
    for x in product((0, 1), repeat=4):
        extensions = []
        for signs in masks:
            a, b, c, d = (u ^ v for u, v in zip(x, signs, strict=True))
            extensions.append(any(row_passes((a, b, z)) and row_passes((1 ^ z, c, d))
                                  for z in (0, 1)))
        assert all(extensions) == (sum(x) % 2 == 0)

    # Exact two-cycle tests with a planted nonconstant orientation and
    # affine offsets with one frustrated red edge.
    s = 32
    n = s*s + 1
    radius = s // 8
    witness = [((17*i + (i*i)//7) % 11) < 5 for i in range(n)]
    targets = [witness[i] ^ witness[(i+s) % n] for i in range(n)]
    assert sum(targets) % 2 == 0
    assert all((a - s*b) % n for a in range(-radius, radius+1) if a
               for b in range(-radius, radius+1) if b)
    chosen = []
    forbidden = set()
    for i in range(n):
        if i not in forbidden:
            chosen.append(i)
            for step in (1, s):
                forbidden.update((i + step*j) % n for j in range(-radius, radius+1))
    triples = [chosen[i:i+3] for i in range(0, len(chosen)-2, 3)]
    for i in range(n):
        # Both split rows at their passing h=1 values, versus h=0 where
        # the red demands give odd total parity.
        red_target = int(i == n-1)
        red_literal = witness[(i+1) % n] ^ (1 ^ red_target)
        blue_literal = witness[(i+s) % n] ^ (1 ^ targets[i])
        p, q = witness[i], 1 ^ witness[i]
        assert row_passes((p, q, red_literal)) and row_passes((p, 1 ^ q, blue_literal))
    for tri in triples:
        assert len(set(tri)) == 3
        a, b, c = (witness[i] for i in tri)
        assert row_passes((a, b, c ^ int(a == b == c)))
    assert sum(int(i == n-1) for i in range(n)) % 2 == 1
    print(f"16 native parity gadget boundaries, {n} paired sites, {len(triples)} "
          f"independent exceptional planes, hidden dimension one, zero-loss blue word.")

    # All generated selector spaces in this small complete raw source:
    # confirm incidence charging, including selectors with dense forms.
    d = 7
    all_rows = [tuple((i+j) % d for j in range(3)) for i in range(d)]
    degree = 3
    cnt = maximum = 0
    for a, b in combinations(range(1, 1 << d), 2):
        span = {a, b, a ^ b}
        hits = sum(any((1 << i) ^ (1 << j) in span for i, j in combinations(row, 2))
                   for row in all_rows)
        assert hits <= 2 * degree
        maximum = max(maximum, hits)
        cnt += 1
    assert maximum < len(all_rows)
    print(f"{cnt} pair-generated spaces, maximum {maximum} of {len(all_rows)} raw planes hit.")


if __name__ == "__main__":
    suite()
