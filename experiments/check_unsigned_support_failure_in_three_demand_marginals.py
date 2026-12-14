"""Real and integer consistency independently versus on shared support."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

import numpy as np
from a_unique_cover_after_deterministic_expansion import Unique, pilot
from public_block_marginals_without_a_candidate import (
    forms,
    local_law,
    triple_support,
    unpack,
)
from unsigned_support_failure_in_three_demand_marginals import (
    Separate,
    binary_read,
    restrict,
)
from visible_clauses_on_two_fixed_demand_matrices import Public


def parity(scope, sign):
    return [
        tuple(-i if b else i for i, b in zip(scope, x, strict=True))
        for x in product(range(2), repeat=3)
        if sum(x) % 2 != sign
    ]


def readout():
    for sign in range(2):
        allowed = {x for x in product(range(2), repeat=3) if sum(x) % 2 == sign}
        t, _ = triple_support(set(product(range(2), repeat=3)) - allowed)
        assert len(t[0, 1, 2]) == 8 and sum(map(len, t.values())) == 150
        assert set(t[3, 4, 5]) == {forms(x)[3:6] for x in allowed}
        # Signed weights are arbitrary here, as long as mass is one.
        for w in product(range(-2, 3), repeat=3):
            weights = dict(zip(sorted(t[3, 4, 5]), [*w, 1 - sum(w)], strict=True))
            bits = [sum(c * unpack(a)[i] for a, c in weights.items()) % 2 for i in range(3)]
            assert tuple(bits) in allowed
    print("Direction support 150 cells each, 250 signed checks, both raw pivot menus include all 8")


def relations(t, n, q):
    rows = [tuple(int(i in a) - int(-i in a) for i in range(1, n + 1)) for a in t]
    first, second, third = rows
    for b, c in product(range(1, q), repeat=2):
        if all((x + b * y + c * z) % q == 0 for x, y, z in zip(first, second, third, strict=True)):
            yield b, c


def verify(s):
    # Distinct classes are never proportional, even modulo 3.
    assert all(
        len({tuple((int(i in a) - int(-i in a)) % q for i in range(1, s.p.n + 1)) for a in s.live})
        == len(s.live)
        for q in (3, 5)
    )
    census = Counter()
    labels = sorted(s.live)
    samples = 0
    for t in combinations(labels, 3):
        w = s.law(t)
        assert sum(w.values()) == 1
        for i, j in combinations(range(3), 2):
            assert restrict(w, (i, j)) == s.pair(t[i], t[j])
        for atom in w:
            assert all(z in s.live[u] for u, z in zip(t, atom, strict=True))
        for q in [3, 5]:
            for b, c in relations(t, s.p.n, q):
                census[q] += 1
                for x, y, z in w:
                    assert (x + b * y + c * z) % q == 0
        samples += len(w)
    assert census == {3: 220, 5: 60}
    print("Normalized directions", len(labels), "triple cells", samples, "dependencies", census)
    # A pure-product attempt outside the exceptional block is wrong at
    # characteristic three: find an actual mixed triple detecting it.
    flat = 0
    for u, v in combinations(s.outside, 2):
        for b, c in relations((s.a, u, v), s.p.n, 3):
            assert (2 + b * 0 + c * 0) % 3 and (2 + b * s.outside[u] + c * s.outside[v]) % 3 == 0
            flat += 1
    assert flat > 0
    print("Missing external correction fails", flat, "mixed triples")


def raw(s):
    # Read the public positions in their original order including all aliases.
    cached = lru_cache(maxsize=None)(s.law)
    s.law = cached
    pairs = {p: s.raw(p) for p in combinations(range(s.p.d), 2)}
    negatives = atoms = 0
    for i, j, k in combinations(range(s.p.d), 3):
        t = s.raw((i, j, k))
        assert all(0 not in w for w in t)
        assert restrict(t, (0, 1)) == pairs[i, j]
        assert restrict(t, (0, 2)) == pairs[i, k]
        assert restrict(t, (1, 2)) == pairs[j, k]
        assert sum(t.values()) == 1
        negatives += sum(v < 0 for v in t.values())
        atoms += len(t)
    print("Raw triples", atoms, "signed cells", negatives, "negative")
    cached.cache_clear()


def two_parallel():
    p = Public(5)
    matrix = {q: [tuple(r.get(j, 0) for j in range(p.d)) for r in p.left[q]] for q in p.left}
    lift = Unique(*pilot(32600), matrix, p.d, homogeneous=False)
    for eta in range(2):
        clauses = parity((2, 3, 4), 0) + parity((2, 3, 5), 0) + parity((4, 5, 1), eta)
        mask = p.mask(clauses)
        for b in range(2):
            rhs = p.trial(mask, 0, b)
            recovered = binary_read(p, rhs)
            hits = [x for x in product(range(2), repeat=5) if all(p.project(rhs, x))]
            if b != eta:
                assert not hits and recovered is None
                fake = Separate(p, rhs, [b, 0, 0, 1, 0])
                verify(fake)
                if not eta:
                    raw(fake)
                continue
            assert len(hits) == 4 and recovered in hits
            # The bitwise signed combination is also an actual word.
            others = [y for y in hits if y != recovered]
            x = (np.array([1, 1, -1]) @ np.array(others)) % 2
            assert tuple(x) == recovered and tuple(x) not in others
            old = {q: np.array(p.project(rhs, x)) % q for q in p.left}
            field = lift.lift(old, rhs=rhs)
            decoded, rank = lift.read(field, rhs=rhs)
            assert rank == 0 and all(np.array_equal(old[q], decoded[q]) for q in p.left)
            print(
                "True", b, "signed readout", tuple(map(int, x)), "complete positions", lift.length
            )


def torus(h):
    # At cell (i,j), vertices i*h+j and h*h+i*h+j carry the horizontal
    # and vertical wires. Split the first joining edge by the marked vertex.
    def u(i, j):
        return (i % h) * h + j % h

    def v(i, j):
        return h * h + u(i, j)

    special = 2 * h * h
    edge = [(u(0, 0), special), (v(0, 0), special)]
    for i, j in product(range(h), repeat=2):
        if i or j:
            edge.append((u(i, j), v(i, j)))
        edge.extend(((u(i, j), u(i, j + 1)), (v(i, j), v(i + 1, j))))
    g = {i: {} for i in range(special + 1)}
    for e, (a, b) in enumerate(edge, 2):
        g[a][b] = g[b][a] = e
    return g


def large():
    g = torus(10)
    names = [tuple(t.values()) for t in g.values()]
    names[-1] += (1,)
    assert len(names) == 201 and len(set(names)) == 201
    assert all(len(t) == 3 for t in names)
    # Even at the extremal small test size every nine-edge observation
    # leaves the pristine horizontal and vertical lines in one majority.
    for a, b, c in product(range(10), repeat=3):
        if a + b + c > 9:
            continue
        assert 10 * (20 - a - b) > len(g) // 2
        assert c < min(10 - a, 10 - b)
    rng = Random(1544)
    cases = 0
    for sign in (0, 1):
        for trial in range(52):
            owner = (trial * 19) % len(names)
            chosen = sorted(set(names[owner] + tuple(rng.sample(range(1, 303), 6))))
            all_law = local_law(g, chosen, 1 - sign, sign)
            for z in all_law:
                assert sum(z[chosen.index(i)] for i in names[owner]) % 2 == int(owner == 200) * sign
            for i in range(len(chosen)):
                take = tuple(j for j in range(len(chosen)) if j != i)
                assert restrict(all_law, take) == local_law(
                    g, [chosen[j] for j in take], 1 - sign, sign
                )
            cases += 1
        # An explicit false word with exactly one violated ordinary row.
        x = [0, 1 - sign, 1] + [0] * 300
        assert [
            i for i, w in enumerate(names) if sum(x[j] for j in w) % 2 != sign * int(i == 200)
        ] == [0]
        x = [0, sign] + [0] * 301
        assert all(sum(x[j] for j in w) % 2 == sign * int(i == 200) for i, w in enumerate(names))
    print("Torus", len(g), "vertices, 302 variables, observed scopes", cases)


if __name__ == "__main__":
    readout()
    two_parallel()
    large()
