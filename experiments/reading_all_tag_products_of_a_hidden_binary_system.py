"""Three controls for tag-dependent coefficients on complete row values."""

from collections import Counter
from itertools import product
from random import Random

from check_rank_timing_on_two_signed_products import formula
from naming_a_multiparty_dnf_term_in_public_clause_activations import (
    public_rows,
    verify,
)
from one_activation_body_for_all_hashes_and_parity_masks import HashBody, parity
from recovering_a_witness_from_an_unsigned_public_duration import (
    ok,
    parity_gate,
    product_gate,
)
from testing_the_rank_profile_of_a_signed_power_mask import rank


def edges(g):
    n = len(g)
    nbr = [set() for _ in g]
    graph = {}
    for y in range(n):
        for u in range(y):
            c = [a ^ b for a, b in zip(g[y], g[u], strict=True)]
            if all(v in (0, y ^ u) for v in c):
                key = tuple(
                    (a, b if v == 0 else b ^ u)
                    for a, b, v in zip([int(bool(v)) for v in c], g[u], c, strict=True)
                )
                graph.setdefault(key, set()).update((u, y))
                nbr[u].add(y)
                nbr[y].add(u)
    assert sum(len(v) for v in nbr) == sum(
        len(c) * (len(c) - 1) for c in graph.values()
    )
    count = Counter()
    for y in range(n):
        for u in range(y):
            shared = nbr[y] & nbr[u]
            if u in nbr[y]:
                (c,) = [c for c in graph.values() if {u, y} <= c]
                assert shared == c - {u, y}
                count[1, len(shared)] += 1
            else:
                assert len(shared) <= 2
                count[0, len(shared)] += 1
    small = [0] * n
    total = 0
    for c in graph.values():
        if len(c) ** 2 <= n:
            for v in c:
                small[v] += len(c) - 1
        else:
            total += len(c)
    assert sum(small) ** 2 <= 9 * n**3 and total**2 <= 4 * n**3
    return count


def averages():
    # A parallel pair of differences has two common neighbours. The first
    # example gives a square and attains that count for opposite vertices.
    square = edges([(0,), (0,), (2,), (2,)])
    assert square == {(0, 2): 2, (1, 0): 4}
    rng = Random(831296)
    counts = Counter()
    for k in range(2, 9):
        for a in range(4):
            choices = [
                (tuple((y if v else 0) for v in [y >> j & 1 for j in range(k - 1)]))
                for y in range(1 << k)
            ]
            if a == 1:
                choices = [tuple(rng.getrandbits(k) for _ in range(2)) for _ in choices]
            if a == 2:
                choices = [(y & 3,) for y in range(1 << k)]
            if a == 3:
                choices = [(0,)] * len(choices)
            counts.update(edges(choices))
    print("neighbour pairs", sum(counts.values()), "nonedge at two", counts[0, 2])

    # Expose the last coordinate. Average over every completion of the
    # exposed row by two others and both of their right sides, at k=4.
    cases = 0
    covered = Counter()
    for trial in range(64):
        g = [tuple(rng.getrandbits(4) for _ in range(2)) for _ in range(8)]
        if trial % 2:
            g = [(y & 3, y & 6) for y in range(8)]
        f = [rng.choice([-1, 1]) for _ in g]
        actual = bydir = 0
        for u, v in product(range(16), repeat=2):
            if rank((8, u, v)) != 3:
                continue
            for s, t in product(range(2), repeat=2):
                y, z = [
                    j for j in range(8) if parity(u & j) == s and parity(v & j) == t
                ]

                def cut(x, f=f, u=u, v=v, g=g):
                    return f[x] * (-1) ** (parity(u & g[x][0]) ^ parity(v & g[x][1]))

                actual += cut(y) * cut(z)
                cases += 1
        for y, z in product(range(8), repeat=2):
            d = y ^ z
            if not d:
                continue
            a, b = (g[y][i] ^ g[z][i] for i in range(2))
            S = sum(
                (-1) ** (parity(u & a) ^ parity(v & b))
                for u, v in product(range(16), repeat=2)
                if not parity(u & d) and not parity(v & d) and rank((8, u, v)) == 3
            )
            match = a in (0, d) and b in (0, d)
            assert S == 24 if match else abs(S) <= 8
            covered[match] += 1
            bydir += S * f[y] * f[z]
        assert bydir == 2 * actual
    print("full row checks", cases, "pairs", covered)


def square_products():
    # Identity generator, k=2. The challenge reads one literal in each row
    # so equality to the chosen literal suffices. Keep the AND products.
    trials = words = 0
    stats = Counter()
    for M in range(1, 4):
        for b in range(2):
            src = set(formula([5]))
            z = M | (b << 2)
            for j in range(3):
                src.update(parity_gate([1 + j, 6 + j], ((z ^ 5) >> j) & 1, 10))
            for j in range(2):
                src.update(product_gate(9 + j, 4 + j, 6 + j, 10))
            src.update(parity_gate([9, 10, 8], 0, 10))
            labels = [w for w in range(1024) if ok(src, w)]
            assert len(labels) == 2
            p = HashBody(10, sorted(src))
            product_names = {}
            for pos, op in enumerate(p.ops, p.mark + 1):
                if op[0] == "and" and op[1] in p.old[3:5] and op[2] in p.old[5:10]:
                    ij = p.old.index(op[1]) - 3, p.old.index(op[2]) - 5
                    product_names.setdefault(ij, pos)
            assert len(product_names) == 10
            for mark in range(2):
                hist = p.history(1, 4, [3] + [0] * (p.q - 2), 2, 1 ^ mark)
                trial = public_rows(p, None, hist)[mark]
                seen = []
                for w in labels:
                    extended = p.complete(hist, mark, [w])
                    assert verify(p, hist, mark, trial, extended)
                    tag = w >> 3 & 3
                    ans = 0
                    for (i, j), pos in product_names.items():
                        val = extended[pos - 1]
                        expr = (
                            (M >> j) & 1
                            if j < 2
                            else parity(M & tag)
                            if j == 2
                            else (M & tag) >> (j - 3) & 1
                        )
                        assert val == ((tag >> i) & 1) * expr
                        stats[mark, i, j] += 1
                        ans |= val << (i * 5 + j)
                    seen.append((tag, ans))
                    words += 1

                # k=2 finite shortcut on every rank-one row. No asymptotic
                # conclusion from the small success.
                def pick(pair):
                    _, values = pair
                    return parity(values & 0b100011)

                assert pick(seen[0]) != pick(seen[1])
                trials += 1
    print("public", p.n, len(p.base), trials, words, sum(stats.values()))


if __name__ == "__main__":
    averages()
    square_products()
