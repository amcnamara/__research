"""Exact projection of zero-loss Walsh equations and local parity hulls."""
from fractions import Fraction
from itertools import product
from random import Random


def lift(mask, sites):
    return sum(1 << v for j, v in enumerate(sites) if mask & (1 << j))


def local_value(word, sites):
    return sum(((word >> v) & 1) << j for j, v in enumerate(sites))


def accepts(word, blocks):
    return all(local_value(word, sites) in allowed for sites, allowed in blocks)


def equations(blocks):
    real, binary = [], []
    for sites, allowed in blocks:
        size = 1 << len(sites)
        for bad in set(range(size)) - allowed:
            # Key 0 is the fixed constant moment, including when the size is 1.
            real.append({lift(mask, sites): Fraction((-1) ** ((mask & bad).bit_count() % 2))
                         for mask in range(size)})
        for mask in range(size):
            parities = {(mask & row).bit_count() % 2 for row in allowed}
            if not parities:
                binary.append({0: 1})
                break
            if mask and len(parities) == 1:
                eq = {1 << v: 1 for j, v in enumerate(sites) if mask & (1 << j)}
                if parities == {1}:
                    eq[0] = 1
                binary.append(eq)
    return real, binary


def eliminate(equations, order, binary=False):
    """Normalized triangular equations with 0 as constant column; None means inconsistent."""
    rank = {column: i for i, column in enumerate(order)}
    pivots = {}
    for original in equations:
        row = original.copy()
        while True:
            columns = row.keys() - {0}
            if not columns:
                if row.get(0):
                    return None
                break
            lead = min(columns, key=rank.__getitem__)
            factor = row[lead]
            if lead not in pivots:
                pivots[lead] = row if binary else {c: v / factor for c, v in row.items()}
                break
            for col, value in pivots[lead].items():
                new = row.get(col, 0) - factor * value
                if binary:
                    new %= 2
                if new:
                    row[col] = new
                else:
                    row.pop(col, None)
    return pivots


def backsolve(columns, pivots, values, binary=False):
    for col in reversed(columns):
        if col in pivots:
            value = -sum(coeff * values[key] for key, coeff in pivots[col].items()
                         if key != col)
            values[col] = value % 2 if binary else value


def chart(n, blocks):
    reals, binary = equations(blocks)
    sites = [1 << i for i in range(n)]
    mixed = {m for eq in reals for m in eq if m.bit_count() >= 2}
    # Eliminating all nonsingletons first leaves exactly the projected equations.
    order = sorted(mixed, key=lambda x: (-x.bit_count(), x)) + sites
    real_pivots = eliminate(reals, order)
    if real_pivots is None:
        return None
    info = [v for v in sites if v not in real_pivots]
    bin_order = [v for v in sites if v not in info] + info
    bin_pivots = eliminate(binary, bin_order, binary=True)
    if bin_pivots is None:
        return None
    free = [v for v in info if v not in bin_pivots]
    return sites, info, real_pivots, bin_pivots, free


def decoded(n, blocks):
    data = chart(n, blocks)
    if data is None:
        return set(), None
    sites, info, real_pivots, bin_pivots, free = data
    words = set()
    for bits in product((0, 1), repeat=len(free)):
        assigned = {0: 1, **dict(zip(free, bits))}
        backsolve(info, bin_pivots, assigned, binary=True)
        spins = {0: 1, **{v: 1 - 2 * assigned[v] for v in info}}
        backsolve(sites, real_pivots, spins)
        if all(spins[v] in (-1, 1) for v in sites):
            word = sum(v for v in sites if spins[v] == -1)
            if accepts(word, blocks):
                words.add(word)
    return words, (len(info), n - len(bin_pivots), len(free))


def cyclic_blocks(n, offset, relation):
    allowed = {word for word in range(8)
               if relation(*((word >> i) & 1 for i in range(3)))}
    return [(tuple(offset + (i + j) % n for j in (0, 1, 3)), allowed) for i in range(n)]


def block_tests():
    even = cyclic_blocks(8, 0, lambda a, b, c: (a + b + c) % 2 == 0)
    sum_local = lambda a, b, c: a == b + c
    addition = cyclic_blocks(7, 0, sum_local)
    combined = even + cyclic_blocks(7, 8, sum_local)
    for n, blocks, dimensions in ((8, even, (8, 0, 0)), (7, addition, (0, 3, 0)),
                                   (15, combined, (8, 3, 0))):
        words, observed = decoded(n, blocks)
        brute = {w for w in range(1 << n) if accepts(w, blocks)}
        assert words == brute == {0}
        assert observed == dimensions
    assert chart(15, combined)[1] == [1 << i for i in range(8)]


def random_checks():
    rng = Random(6297)
    for case in range(150):
        n = rng.randrange(3, 8)
        # Merge different forbidden patterns on the same scope before taking its hull.
        blocks = {}
        for _ in range(rng.randrange(2, 12)):
            sites = tuple(sorted(rng.sample(range(n), rng.randrange(1, 4))))
            allowed = blocks.setdefault(sites, set(range(1 << len(sites))))
            allowed.difference_update(x for x in range(1 << len(sites)) if rng.randrange(3) == 0)
        blocks = list(blocks.items())
        words, _ = decoded(n, blocks)
        assert words == {w for w in range(1 << n) if accepts(w, blocks)}, case
    return 150


def guarded_stop():
    n = 33
    blocks = []
    allowed_cube = set(range(8))
    # For guard bit 1, each implication forbids the displayed pair of data bits.
    # Bits in each forbidden pattern are ordered (guard, antecedent site, consequent site).
    arrows = ((1, 2, 1, 0), (2, 4, 1, 0), (4, 1, 1, 1),
              (1, 8, 0, 0), (8, 16, 1, 0), (16, 1, 1, 0))
    for i in range(n):
        for a, b, v, w in arrows:
            sites = (i, (i + a) % n, (i + b) % n)
            blocks.append((sites, allowed_cube - {1 + 2 * v + 4 * w}))
    assert len({frozenset(sites) for sites, _ in blocks}) == len(blocks) == 198
    for i in range(n):
        local = blocks[6 * i:6 * i + 6]
        sites = [(i + offset) % n for offset in (1, 2, 4, 8, 16)]
        assert all(not accepts((1 << i) | lift(w, sites), local) for w in range(32))
    assert accepts(0, blocks)
    sites, info, _, bin_pivots, free = chart(n, blocks)
    assert len(sites) == len(info) == len(free) == n and not bin_pivots


if __name__ == '__main__':
    block_tests()
    count = random_checks()
    guarded_stop()
    print(f'3 exact block dimensions, {count} brute-force formula comparisons, '
          '33 locally contradictory guards, 198 private triple masks')
