"""Read-once minimum candidate versus a larger monotone decision.

There is no search over distributions. A forced active loss at each positive
applies to every exactly consistent semi-filter on that input.
"""

from functools import cache
from itertools import combinations, product


def table(n, test):
    return sum(int(test(x)) << x for x in range(1 << n))


def check(n, edges, cover_pairs, candidate):
    u = (1 << (1 << n)) - 1
    lit = [table(n, lambda x, i=i: bool(x >> i & 1)) for i in range(n)]
    pos = table(n, lambda x: any(all(x >> i & 1 for i in e) for e in edges))
    neg = u ^ pos
    assert not (candidate & neg) and candidate != pos
    # Every assignment on two distinct raw bits occurs on negatives.
    for g, h in combinations(lit, 2):
        assert all(a & b & neg for a, b in product((g, u ^ g), (h, u ^ h)))
    # Verify the trace containments that force rejection of a true gate.
    paid = []
    for a, b in cover_pairs:
        out = lit[a] & lit[b]
        forced = 0
        for i in range(n):
            if not (out & neg & lit[i]):
                forced |= out & lit[i]
        assert forced and not (forced & neg)
        paid.append(forced)
    union = 0
    for w in paid:
        union |= w
    assert union == pos

    # A function with all n inputs essential and n-1 binary gates
    # must be read-once. Exhaust the root partitions, including negative
    # literals. The canonical ordering of children costs nothing.
    @cache
    def roots(mask):
        if mask.bit_count() == 1:
            x = lit[mask.bit_length() - 1]
            return {x, u ^ x}
        result = set()
        for m in range(1, mask):
            q = mask ^ m
            if m & ~mask or m >= q:
                continue
            for a, b in product(roots(m), roots(q)):
                result.update((a & b, a | b))
        return result

    for f in (candidate, pos):
        for i in range(n):
            assert any(((f >> x) ^ (f >> (x ^ (1 << i)))) & 1 for x in range(1 << n))
    family = roots((1 << n) - 1)
    assert candidate in family and pos not in family
    print(
        n,
        "names",
        n - 1,
        "gates",
        len(family),
        "read-once outputs",
        pos.bit_count(),
        "YES",
        candidate.bit_count(),
        "permitted hits",
        [a.bit_count() for a in paid],
        "forced by first ANDs",
    )


def run():
    check(4, list(combinations(range(4), 3)), [(0, 1), (2, 3)], 1 << 15)
    small = [(0, 1, 2), (3, 4, 5)]
    diag = table(6, lambda x: any(all((x >> i) & 1 for i in edge) for edge in small))
    check(6, [*small, (0, 1, 5)], [(0, 1), (3, 4)], diag)


if __name__ == "__main__":
    run()
