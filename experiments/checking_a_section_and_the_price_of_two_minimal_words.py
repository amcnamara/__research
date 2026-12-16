"""Independent checks for the sharp section review.

CPython 3.13 and z3-solver 4.15.4.0 for the archive imports. Run from
the repository root. No probabilistic assertion depends on these samples.
"""

from collections import Counter
from itertools import combinations, pairwise, product
from math import comb
from random import Random

from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner
from constructing_one_signed_sat_section_from_a_binary_basis import (
    construct,
    position,
    required,
    rivals,
)
from one_sat_row_on_a_dense_section_of_a_parity_kernel import (
    all_assignments,
    bits,
    missed,
    public,
)


def rank(rows):
    pivots = {}
    for word in rows:
        while word:
            p = word.bit_length()
            if p not in pivots:
                pivots[p] = word
                break
            word ^= pivots[p]
    return len(pivots)


def verify(v, rows, x, moves, assignment, log, corners=None):
    """Test containment and unique YES by a second method."""
    q, k = len(rows), len(moves)
    assert (q + 7) // 8 == k
    assert rank(rows + moves) == q
    marked = required(assignment)
    assert marked & x == marked
    assert rank([u & marked for u in moves]) == k
    if corners is not None:
        # Archive all_assignments uses 1 for a *required* clause.
        blocked = ((1 << (8 * comb(v, 3))) - 1) ^ x
        assert all_assignments(corners, blocked, moves) == 1
        return
    # For large controls replay using individual shift enumeration.
    # Prove all guards and check every extension on the initial block,
    # then force each remaining variable with its own local triples.
    a, t = log["guards"], log["extra"]
    b = a + t
    assert k <= 6 and t <= 8
    for mask in range(1 << k):
        shifted = x
        for i in bits(mask):
            shifted ^= moves[i]
        raw = shifted.to_bytes(comb(v, 3), "little")

        def live(z, tri, raw=raw):
            row = tuple(-(j + 1) if z[j] else j + 1 for j in tri)
            p = public(v, row)
            return raw[p // 8] >> (p % 8) & 1

        for base in range(0, a, 3):
            j = min(base, a - 3)
            tri = (j, j + 1, j + 2)
            for z in product(range(2), repeat=3):
                y = assignment.copy()
                y[j : j + 3] = z
                if y != assignment:
                    assert not live(y, tri)
        for g in range(1, 1 << t):
            y = assignment.copy()
            for bit in bits(g):
                y[a + bit] ^= 1
            assert any(not live(y, tri) for tri in combinations(range(b), 3))
        if log["active"] == 0:
            assert shifted & ~marked == 0
            continue
        for i in range(b, v):
            y = assignment.copy()
            y[i] ^= 1
            assert any(not live(y, (j, k0, i)) for j, k0 in combinations(range(b), 2))


def replay():
    rnd = Random(20261216)
    total = steps = maxdim = 0
    declined = []
    for v in (9, 10, 11):
        corners = [missed(v, i) for i in range(1 << v)]
        n = 8 * comb(v, 3)
        for word, c in enumerate(corners):
            y = [(word >> j) & 1 for j in range(v)]
            assert c == required(y)
            assert c == sum(1 << position(v, y, p) for p in combinations(range(v), 3))
        for q in (0, 1, 8, 9, 72, n // 3, n // 2, n - 23, n - 8, n):
            for mode in range(3):
                order = list(range(n))
                if mode == 1:
                    rnd.shuffle(order)
                if mode == 2:
                    order.sort(key=lambda i: i % 8, reverse=True)
                piv = sum(1 << j for j in order[:q])
                rows = [(1 << i) | (rnd.getrandbits(n) & ~piv) for i in order[:q]]
                log = {}
                try:
                    x, moves, y = construct(v, rows, log)
                except ValueError as e:
                    assert str(e) == "outside sufficient size bound"
                    declined.append((v, q, mode, log["guards"], log["active"]))
                    continue
                if (v, q) == (9, 649):
                    assert log["active"] == 21 and log["extra"] == 9
                    assert log["initial_risk"][0] < log["initial_risk"][1]
                verify(v, rows, x, moves, y, log, corners)
                total += 1
                steps += len(log["ranks"]) - 1
                maxdim = max(maxdim, len(moves))
    assert not declined and total == 90
    print(
        "small exhaustive assignment replays, improving steps, maximum dimension",
        total,
        steps,
        maxdim,
    )


def sharp_and_large():
    v = 136
    rnd = Random(1874)
    n = 8 * comb(v, 3)
    for name, rows in [
        ("all signs", [(1 << n) - 1]),
        ("one noisy step", [(1 << i) | ((1 << 8) if i == 7 else 0) for i in range(8)]),
        ("mixed", [(1 << i) | ((rnd.getrandbits(n) >> 19) << 19) for i in range(19)]),
        ("exact rounding", [1 << i for i in range(41)]),
    ]:
        log = {}
        x, moves, y = construct(v, rows, log)
        verify(v, rows, x, moves, y, log)
        if name == "one noisy step":
            assert log["ranks"] == [(1, 0, 1, 0), (1, 1, 0, 432)]
        if name == "all signs":
            # The minimal base alone fails for the complementary witness.
            assert not (required(y) & required([1 - b for b in y]))
            assert log["permitted"] > 0
        print(name, n, log)
    # Keep a real refused small instance, not a mathematical counterexample.
    v = 6
    n = 8 * comb(v, 3)
    rnd = Random(20261216)
    rows = [(1 << i) | ((rnd.getrandbits(n) >> 80) << 80) for i in range(80)]
    try:
        construct(v, rows)
    except ValueError as error:
        assert str(error) == "outside sufficient size bound"
    else:
        raise AssertionError("small boundary changed")
    print("six variables, dimension eighty, sufficient test declines")


def count(h):
    # Count every maximal prefix hit. If a descendant would have no
    # room for another change the worst-case estimate is still an upper bound.
    a, D = 3 * h, 196 * h + 195
    cells = Counter({0: 1})
    total = 0
    for j in range(1, 39):
        nxt = Counter()
        for changed, freq in cells.items():
            for count in [changed, changed + 1]:
                M = comb(a + j, 3) - comb(a + j - count, 3)
                if M >= D + j:
                    total += freq
                else:
                    nxt[count] += freq
        cells = nxt
    assert cells == Counter({0: 1})
    assert total == sum(1 for _ in rivals(a, 38, D))
    return total


def prefix_cost():
    peak = max((count(h), h) for h in range(45))
    assert peak == (12684, 1)
    # For h >= 45 all changes are caught at their first position.
    # The quadratic grows by 9h+3 per step, against a linear growth of 196.
    assert comb(3 * 45, 2) >= 196 * 45 + 196 and 9 * 45 + 3 > 196
    print("maximal prefix bound, guard triples", peak)


def force_movement():
    rnd = Random(206)
    v = 8
    n = 8 * comb(v, 3)
    corners = [missed(v, i) for i in range(1 << v)]
    total = 0
    for _ in range(120):
        q = rnd.randrange(1, 120)
        ps = rnd.sample([i for i in range(n // 2) if i % 8 != 7], q)
        tail = [j for j in range(n // 2, n) if j % 8 != 7]
        rows = [
            (1 << p) | sum(1 << j for j in rnd.sample(tail, rnd.randrange(3)))
            for p in ps
        ]
        log = {}
        x, moves, y = construct(v, rows, log)
        verify(v, rows, x, moves, y, log, corners)
        chain = log["ranks"]
        assert chain[0][:3] == (0, 0, 0)
        assert len(chain) >= 2 and all(a[-1] < b[-1] for a, b in pairwise(chain))
        total += len(chain) - 1
    print("adverse starting assignments, improving steps", 120, total)


def subsets(mask):
    x = mask
    while x:
        yield x
        x = (x - 1) & mask
    yield 0


def yes(corners, x):
    return any(a & x == a for a in corners)


def orientations():
    # All four triples on the first four vertices, each with all eight signs.
    v = 5
    n = 8 * comb(v, 3)
    corners = [missed(v, i) for i in range(1 << v)]
    free = sorted(
        {
            j // 8
            for a in corners
            for j in bits(a)
            if max(map(abs, decode_corner(v, j))) <= 4
        }
    )
    assert len(free) == 4
    mask = sum(255 << (8 * i) for i in free)
    words = [
        sum(1 << (8 * i + j) for i, j in zip(free, P))
        for P in product(range(8), repeat=4)
    ]
    supported = {a & mask for a in corners}
    assert len(words) == 4096 and len(supported) == 16
    rng = Random(270)
    checked = live = 0
    for ext in [0, ((1 << n) - 1) ^ mask] + [
        rng.getrandbits(n) & ~mask for _ in range(64)
    ]:
        hardwired = {w for w in words if yes(corners, ext | w)}
        assert hardwired == {a & mask for a in corners if a & ~mask & ~ext == 0}
        assert hardwired <= supported
        for w in supported:
            pair = list(bits(w))
            left, right = sum(1 << i for i in pair[:2]), sum(1 << i for i in pair[2:])
            assert not yes(corners, ext | left) and not yes(corners, ext | right)
            if w in hardwired:
                live += 1
        for z in words + [mask, 0] + [rng.getrandbits(n) & mask for _ in range(32)]:
            # Existence of a simultaneous true pair among the retained tests.
            assert any((z & w) == w for w in hardwired) == yes(corners, ext | z)
            checked += 1
    print(
        "orientations raw, consistent, viable sum, free-mask trials",
        len(words),
        len(supported),
        live,
        checked,
    )


def two_words():
    # A balanced coordinate kernel with no complete free triple.
    # For each value of bit zero there are four complementary half-blocks.
    v = 6
    n = 8 * comb(v, 3)
    Q = 0
    for j, (i, k) in enumerate(list(combinations(range(1, v), 2))[:8]):
        for b, c in product(range(2), repeat=2):
            y = [0] * v
            y[0], y[i], y[k] = j // 4, b, c
            Q |= 1 << position(v, y, (0, i, k))
    assert Q.bit_count() == 32 and all(
        (Q >> (8 * i) & 255).bit_count() in (0, 4) for i in range(n // 8)
    )
    corners = [missed(v, i) for i in range(1 << v)]
    assert all((w & Q).bit_count() == 4 for w in corners)
    # Enforce that variables 1 through 5 coincide. Pad every equality with variable 0.
    ban = 0
    for j in range(2, v):
        for b, c in product(range(2), repeat=2):
            y = [0] * v
            y[0], y[1], y[j] = b, c, 1 - c
            ban |= 1 << position(v, y, (0, 1, j))
    assert ban & Q and ban & ~Q
    full = (1 << n) - 1
    outside = full & ~ban & ~Q
    words = {a & Q for a in corners if not a & ban}
    assert len(words) == 4
    cases = 0
    for J, L in combinations(words, 2):
        assert not J & L
        # At weight <=4 every sound detector hitting J,L has fixed values.
        # Invert the subset sums in F2 and check the predicted off values.
        coefs = {
            S
            for S in subsets(J | L)
            if S.bit_count() <= 4
            and sum(yes(corners, outside | T) for T in subsets(S)) % 2
        }
        assert coefs == {J, L}
        for S in subsets(J | L):
            truth = yes(corners, outside | S)
            assert truth == (J & S == J or L & S == L)
            predicted = sum(M & S == M for M in coefs) % 2
            if J & S == J and (S ^ J).bit_count() <= 2:
                assert predicted == 1
            if S == J | L:
                assert predicted == 0
            cases += 1
    # Removing either hypothesis can change the conclusion.
    # Common first block, distance only d = 2 on the second.
    for x in range(64):
        p, q, r = (int((x >> (2 * i)) & 3 == 3) for i in range(3))
        assert not p * (q ^ r) or (p and (q or r))
    for x in (15, 51):
        assert x & 3 == 3 and (((x >> 2) & 3 == 3) ^ ((x >> 4) & 3 == 3))
    # Two disjoint words but there are two more competitors in the union.
    hits = set()
    for x in range(256):
        a, b, c, d = (int((x >> (2 * i)) & 3 == 3) for i in range(4))
        if (a ^ c) * (b ^ d):
            assert (a or c) and (b or d)
            if x.bit_count() == 4:
                hits.add(x)
    assert hits == {15, 195, 60, 240}
    print(
        "balanced non-block example, pivot signs banned, minimal words, pair-face trials",
        (Q & ban).bit_count(),
        len(words),
        cases,
    )


if __name__ == "__main__":
    prefix_cost()
    sharp_and_large()
    replay()
    force_movement()
    orientations()
    two_words()
