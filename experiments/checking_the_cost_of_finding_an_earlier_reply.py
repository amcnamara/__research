"""Compare the compressed wire counts to Lean's six SafeFindFiles prints.
Also expand all nonsource field sizes on independent small dimensions.
"""

from itertools import combinations, product
from sys import stdin

from reading_one_bit_from_the_current_signed_pair_bank import End
from selecting_an_earlier_reply_by_its_printed_location import raw_cost, wire


def from_files():
    clauses = 0
    for test in range(6):
        tag, *nums = next(stdin).split()
        b, k, m, size, rows = map(int, nums)
        assert tag == "signed"
        n, cost = raw_cost(k, b, m)
        if test >= 4:
            for i, j in combinations(range(b // 2), 2):
                # One extra 11 request. The compressed location of the
                # printed rare option is measured from zero.
                pin = 324 * k * i + 108 * (k + 5 + 18 * j + 8) + 9 + 3
                cost += 2 + 4 * (11 + pin + n + n + 1)
                n += 2
        assert n == size
        literal = 1 + size + 1
        for _ in range(rows):
            r = list(map(int, next(stdin).split()))
            assert len(r) == 3 and all(1 <= abs(v) <= n for v in r)
            literal += 2 + sum(abs(v) + 2 for v in r)
        assert cost == literal, (b, cost, literal)
        clauses += rows
        print("body", b, m, n, literal, flush=True)
    assert next(stdin, None) is None
    print("signed clauses", clauses)


def tally(e, h):
    # A raw length oracle for tiny inventories. Leave the
    # whole source field as one scalar, checked against clauses above.
    H, l = e.H, e.l
    size0, weight = raw_cost(e.k, 2 * e.N, e.rows + 2 * e.N)

    def encode(x):
        if type(x) is bool:
            return 1
        if isinstance(x, int):
            return x + 1
        if isinstance(x, list):
            return 1 + sum(1 + encode(z) for z in x)
        if isinstance(x, tuple):
            return sum(encode(z) for z in x)
        # A homogeneous Boolean word of symbolic length.
        return 1 + 2 * x.stop

    def address(i, j, z):
        return 108 * (3 * e.k * (e.rows + i) + e.k + 13 + 18 * j) + 9 + 3 * (-z % 3)

    def sign(ban):
        (i, j), (x, y) = ban
        a, b = 2 * (i + H), 2 * (j + H)
        index = address(a, b, 2 * y) if x == y else address(b, e.N + a, 2 * y)
        return ban, index

    pairs = list(combinations(range(H), 2))
    inks = list(product([False, True], repeat=2))
    turns = [((i, j), (bool(x), bool(y))) for i, j, x, y in h]
    cand = [sign((a, u)) for a, u in product(pairs, inks)]
    worlds = [
        s
        for s in product(range(2), repeat=H)
        if all((s[i], s[j]) != (x, y) for i, j, x, y in h)
    ]
    live = [(i, j) for i, j in pairs if len({(s[i], s[j]) for s in worlds}) == 4]
    bank = [(a, [(u, [[False] * H]) for u in inks]) for a in live]
    prev = [
        ((a, u), [False] * H, j, range(size0 + 2 * (l - 1 + len(h))))
        for a, u, j in product(live, inks, range(l))
    ]
    pins = [address(4 * i, 4 * i + 2, 0) for i in range(l)]
    targets = [address(2 * (H + i), 2 * (H + i) + 1, 1) for i in range(H)]
    return (
        encode(
            (H, turns, bank, live, pins, targets, list(map(sign, turns)), cand, prev)
        )
        + weight
    )


def compare():
    count = 0
    extra = 0
    for H in range(4, 10):
        for l in (1, 2, 3):
            e = End.__new__(End)
            e.H, e.N, e.rows, e.l = H, 4 * H + 1, H + 7, l
            e.k = 40 * e.N + 13
            n, _ = raw_cost(e.k, 2 * e.N, e.rows + 2 * e.N)
            e.W = n + 2 * (l - 1)
            h = [(i, i + 1, (i // 2) & 1, (i // 4) & 1) for i in range(0, H - 1, 2)]
            for j in range(len(h) + 1):
                assert wire(e, h[:j]) == tally(e, h[:j])
                count += 1
            for x, y in product(range(2), repeat=2):
                t = [(1, 2, 1 - y, 0), (0, 2, x, 1)] + h[2:]
                assert wire(e, t, [(0, 1)]) == tally(e, t)
                extra += 1
    print("small inventories", count)
    print("three-site inventories", extra)


if __name__ == "__main__":
    compare()
    from_files()
