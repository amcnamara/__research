"""Produce the sharp one-YES section from a basis in public clause order.

A one permits the corresponding sign, whose falsifying pattern is used
as its label. Directions are packed as integers. Input is v and a basis.
The solver has no SAT oracle and uses no random bits. The exhaustive tests
in the separate replay script receive only its returned section.
"""

from collections import defaultdict
from itertools import combinations, islice
from math import comb

from check_binary_rank_selectors_on_both_affine_sat_restrictions import decode_corner


def systematic(rows):
    """Reduced information set, pivoting from low to high."""
    piv = {}
    for x in rows:
        for p, b in piv.items():
            if (x >> p) & 1:
                x ^= b
        if not x:
            raise ValueError("dependent input vectors")
        j = (x & -x).bit_length() - 1
        for p, b in piv.items():
            if (b >> j) & 1:
                piv[p] ^= x
        piv[j] = x
    return piv


def project(rows, mask):
    """Basis of the kernel, and one original preimage per pivot column."""
    echelon = {}
    kernel = []
    representatives = {}
    for row in rows:
        x = row & mask
        u = row
        while x:
            p = x.bit_length() - 1
            if p not in echelon:
                echelon[p] = x, u
                representatives[p] = row
                break
            b, v = echelon[p]
            x ^= b
            u ^= v
        else:
            kernel.append(u)
    return kernel, representatives


def pattern(y, tri):
    i, j, k = tri
    return 7 ^ (4 * y[i] + 2 * y[j] + y[k])


def position(v, y, tri):
    i, j, k = tri
    t = comb(v, 3) - 1 - comb(v - i - 1, 3) - comb(v - j - 1, 2) - (v - k - 1)
    return 8 * t + pattern(y, tri)


def required(y):
    return int.from_bytes(
        bytes(1 << pattern(y, s) for s in combinations(range(len(y)), 3)), "little"
    )


def local_score(w):
    """448 times the Fourier potential contribution when w bits disagree."""
    a = 3 - 2 * w
    return 42 * a + 63 * ((a * a - 3) // 2) + 54 * (-1) ** w


def improve(v, y, piv, cols, rows):
    """Fix each new bit to maximize a sum of conditional local scores."""
    terms = defaultdict(list)
    for p, price in (
        [(p, 0) for p in piv] + [(p, 432) for p in cols] + [(p, -432) for p in rows]
    ):
        tri = tuple(abs(i) - 1 for i in decode_corner(v, p))
        old = pattern(y, tri)
        for t, i in enumerate(tri):
            terms[i].append((t, tri, old, p % 8, price))
    z = list(y)
    for i in sorted(terms):
        totals = [0, 0]
        for t, tri, old, target, price in terms[i]:
            high = pattern(z, tri) >> (3 - t)
            for a in range(1 << (3 - t)):
                sign = (high << (3 - t)) + a
                val = (
                    price * (target == sign)
                    if price
                    else local_score((sign ^ target).bit_count())
                )
                changed = ((sign ^ old) & ((1 << (2 - t)) - 1)).bit_count()
                totals[1 ^ (a >> (2 - t))] += val * (2**changed) * (3**t)
        z[i] = int(totals[1] > totals[0])
    return z


def rank_choice(v, piv, y, log):
    q = len(piv)
    prior = None
    while True:
        marked = required(y)
        right = [p for p in piv if (marked >> p) & 1]
        c = len(right)
        _, minor = project((piv[p] for p in right), ~marked)
        f = len(minor)
        _, extras = project(
            (u for p, u in piv.items() if not (marked >> p) & 1), marked
        )
        e = len(extras)
        H = sum(
            local_score(
                (
                    pattern(y, tuple(abs(i) - 1 for i in decode_corner(v, p))) ^ (p % 8)
                ).bit_count()
            )
            for p in piv
        )
        score = H + 432 * e
        assert prior is None or prior < score
        prior = score
        log["ranks"].append((c, e, f, score))
        if 56 * (c + e) >= 7 * q + 2 * (e + f):
            return y, marked, c + e, e + f
        moving = set(minor.values())
        y = improve(v, y, piv, minor, [p for p in right if piv[p] in moving])


def guard_mask(v, y, a):
    # The last triple can overlap if a equals v.
    if a == 0:
        return 0
    mask = 0
    for start in range(0, a, 3):
        i = min(start, a - 3)
        p = position(v, y, (i, i + 1, i + 2))
        mask |= (255 ^ (1 << (p % 8))) << (p - p % 8)
    return mask


def choose_moves(v, piv, y, marked, k, r, spill, a):
    inside, _ = project(piv.values(), ~marked)
    _, reps = project(inside + list(piv.values()), marked)
    lifted = list(reps.values())
    assert len(lifted) == r
    assert len(project(lifted, ~marked)[1]) == spill
    guard = guard_mask(v, y, a)
    free, _ = project(lifted, guard)
    stable, active = project(free, ~marked)
    moves = (stable + list(active.values()))[:k]
    assert len(moves) == k and all(not (b & guard) for b in moves)
    assert len(project(moves, marked)[1]) == k
    return moves, len(project(moves, ~marked)[1])


def rivals(a, t, D):
    """A prefix represents every completion with that same change set."""

    def walk(j, changed):
        b = a + j
        if comb(b, 3) - comb(b - len(changed), 3) >= D + j and changed:
            yield j, changed
        elif j < t:
            yield from walk(j + 1, changed)
            yield from walk(j + 1, changed + (b,))
        elif changed:
            yield j, changed

    yield from walk(0, ())


def checks(points, images, count):
    """Independent constraints on a forbidden restriction, ordered by last bit."""
    equations, coords = {}, []
    for p in points:
        x = sum(((b[p // 8] >> (p % 8)) & 1) << i for i, b in enumerate(images))
        w = 1 << len(coords)
        while x:
            i = x.bit_length() - 1
            if i not in equations:
                equations[i] = x, w
                break
            col, mask = equations[i]
            x ^= col
            w ^= mask
        else:
            tail = tuple(u for j, u in enumerate(coords) if w >> j & 1)
            assert all(u < p for u in tail)
            yield p, tail
            count -= 1
            if not count:
                return
        coords.append(p)
    raise AssertionError("insufficient nullity")


def prefix_fill(v, a, t, y, D, images, ones, log):
    active = defaultdict(list)
    dead = set()
    count = weight = 0
    unit = 1 << (t + 1)
    for j, delta in rivals(a, t, D):
        m = comb(a + j, 3) - comb(a + j - len(delta), 3)
        # Normally there are at least j checks. If only the final
        # singleton changes are short, spend the spare checks elsewhere.
        quota = min(j + 1, m - D)
        if quota <= 0:
            raise ValueError("outside sufficient size bound")
        z = list(y)
        for i in delta:
            z[i] ^= 1
        points = (
            position(v, z, tri)
            for tri in combinations(range(a + j), 3)
            if any(i in delta for i in tri)
        )
        for left, (p, tail) in enumerate(checks(points, images, quota)):
            active[p].append((count, tail, unit >> (quota - left)))
        count += 1
        weight += unit >> quota
        if weight >= unit:
            raise ValueError("outside sufficient size bound")
    log["initial_risk"] = weight, unit
    log["cylinders"] = count
    for p in sorted(active):
        loss = [0, 0]
        bad = []
        for i, tail, cost in active[p]:
            if i in dead:
                continue
            # w = 1 + x. A rival requires the XOR of w on each dependency to vanish.
            hit = (1 + sum(b not in ones for b in tail)) % 2
            loss[hit] += cost
            bad.append((i, hit))
        choose = int(loss[1] < loss[0])
        if choose:
            ones.add(p)
        dead.update(i for i, hit in bad if choose != hit)
        weight += 2 * loss[choose] - sum(loss)
        assert 0 <= weight < unit
    assert weight == 0 and len(dead) == count


def fill(v, y, moves, a, D, log):
    if a == v or D == 0:
        return set()
    t = next(
        (
            j
            for j in range(min(38, v - a) + 1)
            if a + j >= 3 and comb(a + j - 1, 2) >= D + j
        ),
        None,
    )
    if t is None:
        if v - a > 38 or comb(v - 1, 2) <= D:
            raise ValueError("outside sufficient size bound")
        t = v - a
    b = a + t
    assert comb(b, 2) > D
    log["extra"] = t
    ones = set()
    images = [row.to_bytes(comb(v, 3), "little") for row in moves]
    prefix_fill(v, a, t, y, D, images, ones, log)
    for i in range(b, v):
        z = y.copy()
        z[i] ^= 1
        points = (position(v, z, (l, r, i)) for l, r in combinations(range(b), 2))
        ((p, tail),) = checks(islice(points, D + 1), images, 1)
        # These fresh coordinates are disjoint from all previous ones.
        assert p not in ones and all(u not in ones for u in tail)
        if (len(tail) + 1) % 2 == 0:
            ones.add(p)
    return ones


def construct(v, basis, log=None):
    """Return the permission mask, basis of the isolated section, and witness bits.

    Guaranteed for every basis when v >= 136. Smaller inputs can also pass
    the test in fill. In that range a ValueError makes no negative claim.
    """
    if v < 3 or any(x <= 0 or x.bit_length() > 8 * comb(v, 3) for x in basis):
        raise ValueError("invalid catalogue or directions")
    if log is None:
        log = {}
    log.update(ranks=[], cylinders=0, extra=0)
    piv = systematic(basis)
    k = (len(piv) + 7) // 8
    y, marked, r, spill = rank_choice(v, piv, [0] * v, log)
    g = r - k
    assert g >= 0 and spill <= 28 * g + 27
    a = min(v, 3 * (g // 7))
    moves, D = choose_moves(v, piv, y, marked, k, r, spill, a)
    log.update(q=len(piv), k=k, guards=a, spill=spill, active=D)
    assert D <= spill
    extra = fill(v, y, moves, a, D, log)
    log["permitted"] = len(extra)
    origin = marked
    for j in extra:
        assert not (marked >> j) & 1
        origin |= 1 << j
    return origin, moves, y
