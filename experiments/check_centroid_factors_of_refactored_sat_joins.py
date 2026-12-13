"""Control the refactored joins from actual signed triples, with no decoding keys."""

from collections import Counter
from itertools import combinations, product
from random import Random

from carry_rank_through_the_boolean_verifier import LiteralQuadraticFiber
from centroid_factors_of_refactored_sat_joins import (
    ClauseBlock, FactoredJoin, centroid_factors, units,
)
from semilinear_shift_grouping import bits, independent


class Print:
    def __init__(self, labels):
        self.next = max(labels)
        self.blocks = []

    def site(self):
        self.next += 1
        return self.next

    def begin(self):
        self.blocks.append([])

    def gate(self, names, ok):
        assert len(set(map(abs, names))) == len(names)
        for word in product(range(2), repeat=len(names)):
            if not ok(*word):
                row = tuple(-x if b else x for x, b in zip(names, word))
                self.blocks[-1].append(row + (row[0],)*(3-len(row)))

    def parity(self, names, sign=0):
        names = list(names)
        while len(names) > 3:
            a, b, aux = names.pop(), names.pop(), self.site()
            self.gate((a, b, aux), lambda i, j, k: i ^ j == k)
            names.append(aux)
        self.gate(names, lambda *word: sum(word) & 1 == sign)

    def value(self, names, sign=0):
        if len(names) == 1 and not sign:
            return names[0]
        out = self.site()
        self.parity([out, *names], sign)
        return out

    def mul(self, a, b):
        out = self.site()
        self.gate((a, b, out), lambda i, j, k: i*j == k)
        return out


def legal(rows, word):
    return all(any(word[abs(x)] == int(x > 0) for x in row) for row in rows)


def grids(edges, flip):
    offset = max(map(max, edges))
    boundary = tuple(range(1, offset + 3*len(edges)+1))
    p = Print(boundary)
    for style in range(2):
        p.begin()
        for j, (a, b) in enumerate(edges):
            u, v, z = (offset+3*j+k for k in (1, 2, 3))
            if style == 0:
                p.parity([z, u, v, p.mul(a, b)])
            else:
                # ab = (1+a)(1+b) + a + b + 1 in F2.
                p.parity([a, v, b, u, z, p.mul(-b, -a)], 1 ^ (flip and j == 0))
    return boundary, p.blocks


def check_grids():
    for edges in (((1, 2),), ((1, 2), (2, 3), (3, 4), (4, 1))):
        for flip in (False, True):
            boundary, blocks = grids(edges, flip)
            seen = []
            joint = FactoredJoin(boundary, blocks)
            for block in joint.blocks:
                valid = set()
                for word in range(1 << len(boundary)):
                    if block.summary.evaluate(word) == 0:
                        assert legal(block.rows, block.lift(word, 0))
                        valid.add(word)
                seen.append(valid)
            assert len(seen[0]) == len(seen[1]) == (1 << (len(boundary)-len(edges)))
            pairs = list(combinations(range(len(boundary)), 2))
            for a, b in pairs:
                for side in seen:
                    hist = Counter(((w >> a) & 1, (w >> b) & 1) for w in side)
                    assert set(hist.values()) == {len(side)//4}
            expected = 0 if flip else len(seen[0])
            assert joint.count() == len(seen[0] & seen[1]) == expected
            if expected:
                word = joint.unrank()
                assert all(legal(block, word) for block in blocks)
            print(f"{len(edges)} edges, flipped={flip}, {len(pairs)} equal pairs, "
                  f"{sum(map(len, blocks))} clauses, {expected} joins", flush=True)


def matrix(n, rng):
    while True:
        rows = [rng.getrandbits(n) for _ in range(n)]
        if len(independent(rows)) == n:
            return rows


def scramble(t, flip, seed=571):
    """3m product equations, hidden by two basis changes, plus a signed triangle."""
    assert t % 3 == 0
    rng = Random(seed)
    x = tuple(range(1, 2*t+4))
    masks = tuple(range(len(x)+1, len(x)+t//3+1))
    z = tuple(range(len(x)+len(masks)+1, len(x)+len(masks)+t+4))
    boundary = x + masks + z
    p = Print(boundary)
    p.begin()
    for j, output in enumerate(z):
        p.parity([output, x[j]] + ([masks[j//3]] if j < t else []))
    p.begin()
    directions = [p.value([x[i] for i in bits(r)]) for r in matrix(len(x), rng)]
    a, b, c = directions[-3:]
    products = [p.mul(directions[2*i], directions[2*i+1]) for i in range(t)]
    triangle = (p.mul(a, b), p.mul(a, c), p.mul(b, c))
    for j, row in enumerate(matrix(t, rng)):
        signal = p.value([x[j], *(products[i] for i in bits(row))])
        p.parity([signal, masks[j//3], z[j]])
    for i, delta in enumerate(triangle):
        p.parity([z[t+i], x[t+i], delta], 1 ^ int(flip and i == 2))
    for block in p.blocks:
        rng.shuffle(block)
    return boundary, p.blocks


def check_hidden():
    for t in (3, 6, 12, 24):
        for flip in (False, True):
            boundary, blocks = scramble(t, flip)
            joint = FactoredJoin(boundary, blocks)
            expected = 0 if flip else 3**t << (t//3)
            assert joint.count() == expected
            assert sorted(joint.ranks) == [1]*t+[3]
            if expected:
                addresses = (range(expected) if t == 3 else (0, 1, expected//2, expected-1))
                checked = set()
                for index in addresses:
                    word = joint.unrank(index)
                    assert all(legal(block, word) for block in blocks)
                    checked.add(tuple(sorted(word.items())))
                assert len(checked) == len(addresses)
            raw = LiteralQuadraticFiber([row for block in blocks for row in block])
            assert raw.rank == t+3
            if t <= 6:
                assert raw.count() == expected
            print(f"t={t}, flipped={flip}, {len(boundary)} boundary, {len(raw.variables)} names, "
                  f"{sum(map(len,blocks))} clauses, {raw.rank} old to {max(joint.ranks)} "
                  f"largest, {len(joint.summary.rows)} rows, {joint.count()} joins", flush=True)


def check_repeated():
    # Reuse the boundary, but transport each block's private labels freshly.
    boundary, pair = grids(((1, 2), (2, 3), (3, 4), (4, 1)), False)
    _, opposite = grids(((1, 2), (2, 3), (3, 4), (4, 1)), True)
    labels = set(boundary)
    for flip in (False, True):
        blocks = []
        for i in range(32):
            rows = (opposite if flip and i == 31 else pair)[i % 2]
            def replace(x):
                return x if abs(x) in labels else x + (i+1)*100*(1 if x > 0 else -1)
            h = 10000 + i
            # One genuinely unused private bit, present in a tautology.
            blocks.append([tuple(map(replace, row)) for row in rows] + [(h, -h, h)])
        joint = FactoredJoin(boundary, blocks)
        assert joint.count() == (0 if flip else 1 << 44)
        assert len(joint.summary.rows) == 4 + flip
        assert joint.summary.free == 32
        if not flip:
            words = [joint.unrank(i) for i in (0, (1 << 44)-1)]
            assert words[0] != words[1]
            assert all(legal(rows, w) for w in words for rows in blocks)
    print("32 joins, four shared rows, 32 free private bits, counts 2^44 and zero")


def check_cross_terms():
    # T is identical in the two examples. Only the second output's linear term changes.
    def q(x, leak):
        a, b, c, d = [(x >> i) & 1 for i in range(4)]
        return (a*b) | ((c*d ^ (a if leak else 0)) << 1)
    assert [len(centroid_factors(4, 2, lambda x: q(x, leak)))
            for leak in (False, True)] == [2, 1]
    assert [sum(q(x, leak) == 0 for x in range(16)) for leak in (False, True)] == [9, 7]
    # A triangular chain of cross terms prevents every proper split.
    for n in range(2, 9):
        def chain(x):
            a = sum(((x >> (2*i)) & 1) << i for i in range(n))
            b = sum(((x >> (2*i+1)) & 1) << i for i in range(n))
            return (a & b) ^ ((a << 1) & ((1 << n)-1))
        assert len(centroid_factors(2*n, n, chain)) == 1
    print("unchanged polar, 9 versus 7 full roots, unsplit leakage chains through 8 outputs")

    # A high-dimensional quadratic must use the Gauss arm before the prefix tail.
    boundary = tuple(range(1, 33))
    for bit in range(2):
        p = Print(boundary)
        p.begin()
        p.parity([p.mul(j, j+1) for j in boundary[::2]], bit)
        joined = FactoredJoin(boundary, p.blocks)
        assert joined.ranks == (1,)
        assert joined.count() == (1 << 31) + (-1)**bit*(1 << 15)
        assert legal(p.blocks[0], joined.unrank(joined.count()-1))
    print("32-dimensional quadratic, both shifted Gauss counts and literal final witnesses")


def check_small():
    rng = Random(9003)
    tested = 0
    for n in range(1, 8):
        names = tuple(range(1, n+1))
        for _ in range(42):
            blocks = []
            for _ in range(2):
                rows = []
                for _ in range(rng.randrange(7)):
                    a, b, c = (rng.choice(names)*rng.choice((-1, 1)) for _ in range(3))
                    rows.append((a, b, c))
                    if len(set(map(abs, (a, b, c)))) == 3:
                        rows.append((a, -b, -c))
                blocks.append(rows)
            joint = FactoredJoin(names, blocks)
            literal = {word for word in product(range(2), repeat=n)
                       if all(legal(rows, dict(zip(names, word))) for rows in blocks)}
            assert joint.count() == len(literal)
            for i in range(len(literal)):
                word = joint.unrank(i)
                literal.remove(tuple(word[v] for v in names))
            assert not literal
            tested += 1
    for invalid in (lambda: ClauseBlock([1], [(1,2,3)]),
                    lambda: FactoredJoin([1], [[(2,2,2)], [(2,2,2)]])):
        try:
            invalid()
        except ValueError:
            continue
        raise AssertionError("accepted invalid private interface")
    print(f"{tested} literal CNF fibers fully unranked, two invalid private interfaces rejected")


if __name__ == "__main__":
    check_small()
    check_cross_terms()
    check_repeated()
    check_grids()
    check_hidden()
