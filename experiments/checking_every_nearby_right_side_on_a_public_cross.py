"""A fixed signed cross where every close but distinct active RHS is easy.

The large case uses all projected binary positions, all program offsets,
and all defects through weight three. The literal received case checks both
public trial arrays, the prescribed signature, and the printed witness.
"""
from collections import Counter
from itertools import combinations, product
from math import comb

from reading_a_signed_cross_through_binary_hash_paths import (
    HashBody, Program, all_clauses, binary_rank, center, large_check, matches,
    old_words, parity, parse, pattern, public_rows, read_source, source, verify,
)

ANCHOR = ((0, 3), (3, 6), (1, 4), (2, 7), (5, 8))


def positions(x):
    while x:
        y = x & -x
        yield y.bit_length()-1
        x ^= y


def dot(matrix, x):
    return sum(parity(a & x) << j for j, a in enumerate(matrix))


def columns(rows, n):
    out = [0]*n
    for i, row in enumerate(rows):
        for j in positions(row):
            out[j] |= 1 << i
    return out


def mix(matrix, rows):
    result = []
    for row in matrix:
        word = 0
        for i in positions(row):
            word ^= rows[i]
        result.append(word)
    return tuple(result)


def inverse(rows):
    n = len(rows)
    aux = [(1 << (i+n)) | v for i, v in enumerate(rows)]
    for i in range(n):
        j = next(j for j in range(i, n) if aux[j] >> i & 1)
        aux[i], aux[j] = aux[j], aux[i]
        for k in range(n):
            if i != k and aux[k] >> i & 1:
                aux[k] ^= aux[i]
    result = tuple(x >> n for x in aux)
    assert mix(result, rows) == mix(rows, result) == tuple(1 << i for i in range(n))
    return result


def panel(data, transform, old):
    """old already includes the signs of the physical trit indicators."""
    f, k, _, u, _ = data
    assert len(transform) == len(old) == f+1
    mixed = mix(transform, old)
    rows = []
    for i, a in enumerate(mixed):
        link = ((1 << i) if i < f else 0) | ((1 << (i-1)) if i else 0)
        rows.append(a ^ (link << (3*k+1)) ^ parity(u & link))
    return tuple(rows)


def change(rows, defect):
    return tuple(a ^ (defect >> i & 1) for i, a in enumerate(rows))


def public_binary(data, rows):
    """Use the trit center read from the public source and check the path."""
    f, k, _, u, _ = data
    c = center(*data)
    last = x = 0
    for i, a in enumerate(rows):
        expected = ((1 << i) if i < f else 0) | ((1 << (i-1)) if i else 0)
        assert (a >> (3*k+1)) == expected
        last ^= parity((2*c+1) & a)
        if i < f:
            x |= last << i
    if last:
        return None
    word = c ^ (x << (3*k))
    assert matches(rows, word)
    assert word >> (3*k) == (u ^ x)
    return word


def anchor():
    covered = Counter()
    masks = tuple((1 << a) | (1 << b) for a, b in ANCHOR)
    for letters in product(range(3), repeat=3):
        w = sum(1 << (i*3+a) for i, a in enumerate(letters))
        covered[dot(masks, w)] += 1
    assert covered[0] == 1 and not covered[6] and len(covered) == 23
    print("unattainable anchor offsets", sorted(set(range(32))-set(covered)))
    return masks


def physical():
    masks = anchor()
    data = (4, 3, 173, 10, (1, 0, 0))
    n = 13
    L = columns((6, 11, 12, 17, 24), 5)
    original = tuple((mask << 1) | parity(mask & data[2]) for mask in masks)
    rows = panel(data, inverse(L), original)
    assert binary_rank([a >> 1 for a in rows]+[7, 56, 448]) == 8
    p = HashBody(n, source(*data))
    old = tuple(old_words(data))
    assert set(old) == {w for w in range(1 << n) if p.verified(w)}
    blank = HashBody(n, [])
    tap = 2
    pair_count = restored = 0
    stats = Counter()
    for e in range(32):
        new = change(rows, e)
        actual = [w for w in old if matches(new, w)]
        direct = public_binary(data, new)
        assert bool(parity(e)) == (direct is not None)
        if direct is not None:
            assert direct in actual
        stats[e.bit_count(), len(actual)] += 1
        if e.bit_count() > 1:
            continue
        word, = actual
        if e == 0:
            assert direct is None and word == center(*data[:4], (0, 0, 0))
        else:
            assert word == direct
        for z in range(2):
            history = p.history(5, 4, [*new]+[0]*(p.q-6), tap, z)
            arms = public_rows(p, None, history)
            if e == 0:
                if z == 0:
                    original_arms = []
                original_arms.append(arms)
            else:
                expected = 2*p.width_bits+(n+1)*(e.bit_length()-1)
                for side in range(2):
                    before = original_arms[z][side]
                    index, = [i for i, (a, b) in enumerate(zip(before, arms[side], strict=True))
                              if a != b]
                    assert index == expected
                    assert {before[index], arms[side][index]} == {(index, 1, 1), (index, 2, 2)}
            _, seen, decoded, probe = parse(blank, arms)
            received = pattern(n, read_source(blank, arms[0]))
            assert decoded == history and seen == new and probe == tap
            assert received == data and arms == public_rows(p, None, decoded)
            if e:
                assert public_binary(received, seen) == word
            answer = z ^ parity(probe & p.field.tag(word, p.t))
            assert answer == z ^ int(bool(e))
            for w in {word, center(*data)}:
                for side in range(2):
                    got = verify(p, decoded, side, arms[side], p.complete(decoded, side, [w]))
                    assert got == (w == word and side == answer)
                    restored += 1
            pair_count += 1
    print("13 old names", len(old), "words", p.n, "names", len(p.base), "clauses",
          pair_count, "paired arrays", restored, "lifts, radius one")
    print("distance and count", sorted(stats.items()))

def parity_block(m):
    # Encode 1 || index by the direct sum of two binary [16, 5, 8]
    # affine-function tables. At any three or fewer indices their sum
    # is nonzero, since odd subsets retain the leading bit.
    assert m <= 512
    def encode(x):
        return sum(parity(x & (i | 16)) << i for i in range(16))

    def both(x):
        return encode(x >> 5) << 16 | encode(x & 31)

    assert min(both(x).bit_count() for x in range(1, 1024)) == 8
    return columns([both(512+j) for j in range(m)], 32)


def supplement(rows, m, count):
    # Choose coordinate rows independent modulo the given span.
    r = binary_rank(rows)
    extra = []
    for i in range(m):
        if binary_rank([*rows, *extra, 1 << i]) > r+len(extra):
            extra.append(1 << i)
            if len(extra) == count:
                return extra
    raise AssertionError("insufficient spare coordinates")


def transform(p, B):
    n = p.k*3
    v = center(*p.data) & ((1 << n)-1)
    m, g = p.width(), len(B)
    full = (1 << m)-1
    assert 6*g < m and len(p.aux) >= 3*g
    # A fixed contradiction at the visible trit center.
    special = next(i for i, (a, b, offset) in enumerate(p.links)
                   if offset < 2 and parity((v ^ p.signs) & ((1 << a) | (1 << b))) != offset)
    internal = {frozenset((a, b)): i for i, (a, b, _) in enumerate(p.links)}
    blocks = [[internal[frozenset((a+9*j, b+9*j))] for a, b in ANCHOR] for j in range(g)]
    assert all(special not in block for block in blocks)
    assert all(not p.links[i][2] for block in blocks for i in block)
    L = [0]*m
    L[special] = full
    extra = supplement([*B, full], m, 5*g)
    risk = [0]*m
    for j, block in enumerate(blocks):
        r = extra[5*j:5*j+5]
        for bit in r:
            risk[bit.bit_length()-1] = 1 << j
        toggled = B[j] ^ r[1]
        for i, a in zip(block, [r[0], toggled, r[2] ^ toggled, r[3], r[4]], strict=True):
            L[i] = a
    assert len(set(sum(blocks, []))) == 5*g
    sparse = iter(supplement([a for a in L if a], m, m-5*g-1))
    L = tuple(a or next(sparse) for a in L)
    assert binary_rank(L) == m
    # Directly compare the guard syndromes on each basis vector, hence
    # every vector by linearity. Risky groups need not be invalid.
    for i in range(m):
        clean = dot(B, 1 << i)
        for j, block in enumerate(blocks):
            if not risk[i] >> j & 1:
                actual = dot([L[k] for k in block], 1 << i)
                assert actual == (6 if (clean >> j) & 1 else 0)
    return L, blocks, risk, special


def all_defects(B, risk, m):
    vec = columns(B, m)
    count = Counter()
    worst = [len(B)]*4
    for w in (1, 2, 3):
        for indices in combinations(range(m), w):
            hit = unsafe = 0
            for i in indices:
                hit ^= vec[i]
                unsafe |= risk[i]
            assert unsafe.bit_count() <= w
            value = (hit & ~unsafe).bit_count()
            if value < worst[w]:
                worst[w] = value
            count[w] += 1
        assert count[w] == comb(m, w) and worst[w] >= 8-w
    a, b, c, d = range(4)
    assert not vec[a] ^ vec[b] ^ vec[c] ^ vec[d]
    print("all protected changes", sorted(count.items()), "minimum clean bad guards", worst[1:])


def projected():
    p = Program(3, all_clauses(3))
    m = p.width()
    B = parity_block(m)
    L, blocks, risk, special = transform(p, B)
    H = inverse(L)
    print("projected", p.k, "trits", p.f, "binary sites", m, "rows", len(B),
          "anchors, parity at", special)
    # Check exact mechanics on all 256 point programs, independently of the
    # enumeration of the defect masks, which have identical guard effects
    # for every program. The two checks are a product by linearity.
    positions_seen = {}
    forced = {}
    sizes = Counter()
    neighbors = 0
    answer_counts = Counter()
    for code in range(256):
        old = p.rows(code)
        new = panel(p.data, H, old)
        if code == 0:
            fixed = tuple(x >> 1 for x in new)
            assert binary_rank([*fixed, *[7 << (3*j) for j in range(p.k)]]) == m+p.k
        assert fixed == tuple(x >> 1 for x in new)
        assert public_binary(p.data, new) is None
        assert mix(L, [a ^ (((a >> (1+3*p.k)) << (1+3*p.k)) |
                            parity((a >> (1+3*p.k)) & p.data[3])) for a in new]) == old
        rhs = sum((a & 1) << i for i, a in enumerate(new))
        positions_seen[rhs] = code
        solutions = large_check(p, code)
        assert all(matches(new, w) for w in solutions)
        mark, shift = p.marker()
        center_bit = shift ^ parity(mark & (2*center(*p.data)))
        answers = {shift ^ parity(mark & (2*w)) for w in solutions}
        answer_counts[tuple(sorted(answers))] += 1
        sizes[len(solutions)] += 1
        if len(answers) == 1:
            forced[rhs] = next(iter(answers))
            for i in range(m):
                alt = change(new, 1 << i)
                word = public_binary(p.data, alt)
                assert word is not None
                assert shift ^ parity(mark & (2*word)) == center_bit
                neighbors += 1
            for defect in (3, 24, 7, 1 | (1 << (m-2)) | (1 << (m-1))):
                alt = change(new, defect)
                assert (public_binary(p.data, alt) is not None) == bool(parity(defect))
                delta = mix(L, [a ^ b for a, b in zip(alt, new, strict=True)])
                assert any(sum(delta[k] << j for j, k in enumerate(block)) == 6
                           for block in blocks)
    assert sizes == {i: comb(8, i) for i in range(9)}
    assert answer_counts == {(): 1, (0,): 15, (1,): 15, (0, 1): 225}
    assert len(positions_seen) == 256
    minimum = min((a ^ b).bit_count() for a, b in combinations(positions_seen, 2))
    assert minimum == 4
    a, b = next((a, b) for a, b in product(forced, repeat=2)
                if (a ^ b).bit_count() == minimum and forced[a] < forced[b])
    assert not parity(a ^ b)
    print("radius four live targets", positions_seen[a], positions_seen[b],
          "changed positions", list(positions(a ^ b)))
    print("target answers", sorted(answer_counts.items()), "closest targets", minimum,
          "verified direct neighbors", neighbors)
    all_defects(B, risk, m)


if __name__ == "__main__":
    projected()
    physical()
