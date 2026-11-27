"""Compare source binary propagation, critical-row selectors, and prism projections."""

from functools import lru_cache
from itertools import combinations, product
from random import Random

from three_hole_augmentations import two_sat


@lru_cache(None)
def truth(n, literals):
    return sum(1 << x for x in range(1 << n)
               if any(bool(x & (1 << (abs(lit)-1))) == (lit > 0) for lit in literals))


@lru_cache(None)
def binary_rows(n):
    return tuple((u, v) for a in range(1, n+1) for b in range(a, n+1)
                 for u in (-a, a) for v in (-b, b) if abs(u) != abs(v) or u == v)


def all_words(n):
    return (1 << (1 << n))-1


def models(n, rows, start=None):
    out = all_words(n) if start is None else start
    for row in rows:
        out &= truth(n, tuple(row))
    return out


def hull(n, support):
    return models(n, [c for c in binary_rows(n) if not support & ~truth(n, c)])


def feasible(n, base, pins):
    return two_sat(n, list(base)+[(s, s) for s in pins]) is not None


def probe(n, base, triples):
    """Implement the one-pin rule through SCC-based 2SAT queries."""
    if not feasible(n, base, ()):
        return set(base)
    literals = tuple(l for i in range(1, n+1) for l in (-i, i))
    pairs = {(s, t) for s, t in product(literals, repeat=2) if feasible(n, base, (s, t))}
    added = set()
    for s in literals:
        if (s, s) not in pairs:
            continue
        for row in triples:
            allowed = [t for t in row if (s, t) in pairs]
            if not allowed:
                added.add((-s, -s))
            if len(allowed) == 1 and (s, -allowed[0]) in pairs:
                added.add((-s, allowed[0]))
    return set(base) | added


def fast_probes(n, base_mask, row):
    """Independent finite-word version, used for exhaustive three-bit checks."""
    added = []
    for i in range(1, n+1):
        for s in (i, -i):
            possible = base_mask & truth(n, (s,))
            if not possible:
                continue
            options = [lit for lit in row if possible & truth(n, (lit,))]
            if not options:
                added.append((-s,))
            elif len(options) == 1:
                added.append((-s, options[0]))
    return models(n, added, base_mask)


def small_hulls():
    n = 3
    backgrounds = {hull(n, subset) for subset in range(1 << (1 << n))}
    checked = 0
    for background, signs in product(backgrounds, product((-1, 1), repeat=3)):
        row = tuple(s*(j+1) for j, s in enumerate(signs))
        assert fast_probes(n, background, row) == hull(n, background & truth(n, row))
        checked += 1
    return checked


BLOCK_B = [(-2, -5), (1, -5), (1, -2)]
BLOCK_T = [(-1, -3, 5), (1, -3, -4), (-2, 3, -4), (-1, 2, -4), (-1, 4, 5)]


def sharing_checks():
    n = 5
    base = set(BLOCK_B)
    start = models(n, base)
    for row in BLOCK_T:
        for keep in range(3):
            singleton = tuple(l if j == keep else -l for j, l in enumerate(row))
            assert feasible(n, base, singleton)
    sizes = [start.bit_count()]
    while True:
        base = probe(n, base, BLOCK_T)
        nxt = models(n, base)
        if nxt == start:
            break
        sizes.append(nxt.bit_count())
        start = nxt
    assert sizes == [16, 11, 10, 8, 5]
    assert start == models(n, BLOCK_B+BLOCK_T)
    words = [i for i in range(1 << n) if (start >> i) & 1]
    assert words == [0, 4, 8, 17, 21]
    assert all(any(sum(bool(w & (1 << (abs(l)-1))) == (l > 0) for l in row) == 1
                   for row in BLOCK_T) for w in words)
    for row in BLOCK_T:
        assert any(not (start & ~truth(n, pair)) for pair in combinations(row, 2))
    # Remove all binary syntax, then take the global two-group hulls until stable.
    raw = list(BLOCK_T)
    for j, pair in enumerate(BLOCK_B):
        fresh = 6+j
        raw.extend([pair+(fresh,), pair+(-fresh,)])
    n = 8
    support = all_words(n)
    while True:
        nex = support
        for a, b in combinations(raw, 2):
            nex &= hull(n, models(n, [a, b], support))
        if nex == support:
            break
        support = nex
    assert support == models(n, raw) and support.bit_count() == 40
    # Arbitrary polarities and overlap: two copies share one variable and a binary spine.
    n = 9
    rng = Random(719)
    checked = 0
    for _ in range(8):
        link = [rng.choice((-1, 1))*j for j in (5, 6, 7, 8, 9)]
        def rename(row):
            return tuple((1 if l > 0 else -1)*link[abs(l)-1] for l in row)
        combined_b = BLOCK_B+[rename(c) for c in BLOCK_B]+[(1, -9), (3, 6)]
        combined_t = BLOCK_T+[rename(c) for c in BLOCK_T]
        theory = models(n, combined_b)
        while True:
            nex = theory
            for c in combined_t:
                nex &= fast_probes(n, theory, c)
            if nex == theory:
                break
            theory = nex
        assert theory == models(n, combined_b+combined_t)
        checked += 1
    return sizes, checked


def field_controls():
    # GF(27), modulus X^3 + 2X + 1. This cubic has no F_3 root.
    def digits(a):
        return [a % 3, (a//3) % 3, a//9]
    def encode(a):
        return sum(x % 3 * 3**i for i, x in enumerate(a))
    @lru_cache(None)
    def mul(a, b):
        coeff = [0]*5
        for i, x in enumerate(digits(a)):
            for j, y in enumerate(digits(b)):
                coeff[i+j] += x*y
        for j in (4, 3):
            coeff[j-3] -= coeff[j]
            coeff[j-2] -= 2*coeff[j]
        return encode(coeff[:3])
    def cube(a):
        return mul(a, mul(a, a))
    def tr(a):
        val = encode([sum(d) for d in zip(digits(a), digits(cube(a)), digits(cube(cube(a))))])
        assert val in (0, 1, 2)
        return val
    patterns = []
    for a, b in product(range(27), repeat=2):
        vals = []
        for _ in range(5):
            vals.append(tr(b))
            b = mul(b, a)
        patterns.append(tuple(vals))
    covered = 0
    for k in range(3):
        for indices in combinations(range(5), k):
            for misses in product(range(3), repeat=k):
                assert any(all(d[j] != h for j, h in zip(indices, misses)) for d in patterns)
                covered += 1
    # Use the actual charts on five native ternaries with independent known and unknown modes.
    rng = Random(321)
    attempts = 0
    for _ in range(60):
        rows = [tuple(i*rng.choice((-1, 1)) for i in rng.sample(range(1, 7), 3)) for _ in range(5)]
        if not any(all(sum(bool(w & (1 << (abs(l)-1))) == (l > 0) for l in c) >= 1 for c in rows)
                   and sum(sum(bool(w & (1 << (abs(l)-1))) == (l > 0) for l in c) == 1
                           for c in rows) <= 2 for w in range(64)):
            continue
        for d in patterns:
            pairs = [c[:j]+c[j+1:] for c, j in zip(rows, d)]
            w = two_sat(6, pairs)
            if w is not None:
                assert all(any((abs(l) in w) == (l > 0) for l in c) for c in rows)
                break
        else:
            raise AssertionError("missed a promised word")
        attempts += 1
    return covered, attempts


def prism_checks():
    edges = [(a, (a+1) % 3) for a in range(3)]+[(a+3, (a+1) % 3+3) for a in range(3)]
    edges.extend((a, a+3) for a in range(3))
    scopes = [tuple(i+1 for i, e in enumerate(edges) if v in e) for v in range(6)]
    assert all(len(c) == 3 for c in scopes)
    vertex = []
    for scope in scopes:
        equations = []
        for parity in range(2):
            native = [tuple(-v if x & (1 << i) else v for i, v in enumerate(scope))
                      for x in range(8) if x.bit_count() % 2 != parity]
            equations.append(models(9, native))
            for localword in range(8):
                if localword.bit_count() % 2 == parity:
                    assert sorted(sum(bool(localword & (1 << j)) == (l > 0) for j, l in enumerate(c))
                                  for c in native) == [1, 1, 1, 3]
        vertex.append(equations)
    groups = charges = 0
    for choice in product((None, 0, 1), repeat=6):
        support = all_words(9)
        for j, bit in enumerate(choice):
            if bit is not None:
                support &= vertex[j][bit]
        if None in choice:
            assert hull(9, support) == all_words(9)
            groups += 1
        else:
            assert bool(support) == (sum(choice) % 2 == 0)
            charges += 1
    return groups, charges


def semantic_closure():
    # Every accepted primary assignment has its full deterministic gate trace.
    checked = 0
    for table in range(16):
        valid = []
        for mode, x, z in product(range(2), range(4), range(8)):
            fx = (table >> x) & 1
            default = not mode and not x and not z
            active = bool(mode and fx and z)
            if default or active:
                trace = mode | (x << 1) | (z << 3) | (fx << 6) | (default << 7) | (active << 8)
                valid.append(trace)
        assert any(not (w & 63) for w in valid)
        closed = all(((u & v) | (u & w) | (v & w)) in valid for u, v, w in combinations(valid, 3))
        assert closed == (table == 0)
        checked += 1
    return checked


if __name__ == "__main__":
    rounds, joins = sharing_checks()
    covered, runs = field_controls()
    groups, signings = prism_checks()
    print(f"Verified {small_hulls()} exact one-clause binary hulls, implication rounds {rounds}, "
          f"40 proper-source extensions and {joins} signed shared-site joins.")
    print(f"Verified {covered} field-selector hazards, {runs} source searches, "
          f"{groups} unrestricted proper vertex-subsystem pair hulls and {signings} complete prism charges.")
    print(f"Verified {semantic_closure()} always-satisfiable semantic closure controls.")
