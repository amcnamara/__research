"""Projected address sampling on a three-regular pair with unequal lift counts."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from random import Random

from one_batch_for_distinct_pinned_syndromes import (
    Bucket, plan, response, residual, trial_law, weighted_draw,
)


ROWS = (8212, 1120, 262184, 4162, 16408, 65696, 8388614, 32897,
        4194372, 2066, 65545, 1048705, 131840, 2097920, 131840, 8425472,
        8667136, 565248, 5244928, 1115136, 2752512, 280576, 4726784, 2102272)
FREE = (1, 4, 5, 10)
SHIFT = 3200
BUCKETS = tuple(Bucket(a, b, i) for a, b, i in product(range(16), range(4), (1, 2)))
SEEDS = range(32)
SUPPORT = (2, 5, 6, 9, 10)


def syndrome(x, rows=ROWS):
    return sum(((row & x).bit_count() % 2) << i for i, row in enumerate(rows))


def solve(address, extra):
    """Eliminate at fixed bits 0 and 8 without any distance test."""
    system = list(ROWS) + [1, 256]
    rhs = address | (extra << 24)
    pivots = {}
    for i, row in enumerate(system):
        bit = (rhs >> i) & 1
        while row:
            p = row.bit_length() - 1
            if p not in pivots:
                pivots[p] = row, bit
                break
            old, sign = pivots[p]
            row ^= old
            bit ^= sign
        else:
            if bit:
                return None
    assert len(pivots) == 24
    answer = 0
    for i in range(24):
        row, bit = pivots[i]
        answer |= ((bit + (answer & row).bit_count()) % 2) << i
    return answer


def address(y):
    return 4 | sum(((y >> i) & 1) << j for i, j in enumerate(FREE))


@cache
def lifts(y, w):
    base = address(y)
    return solve(base, w & 3), solve(base ^ SHIFT, w >> 2)


@cache
def valid(y, w):
    pair = lifts(y, w)
    for x, s in zip(pair, (address(y), address(y) ^ SHIFT)):
        if x is None or x.bit_count() > 3 or syndrome(x) != s:
            return False
    return True


def fixture():
    assert all(row.bit_count() == 3 for row in ROWS)
    assert all(syndrome(1 << i).bit_count() == 3 for i in range(24))
    assert syndrome(1) == SHIFT and syndrome(255) == syndrome(768) == 0
    assert {solve(0, w) for w in range(4)} == {0, 255, 768, 255 ^ 768}
    assert min(x.bit_count() for x in (255, 255 ^ 768)) > 6
    balls = defaultdict(list)
    for k in range(4):
        for sites in combinations(range(24), k):
            x = sum(1 << i for i in sites)
            balls[syndrome(x)].append(x)
    assert len([s for s in balls if s ^ SHIFT in balls]) == 508
    sizes = []
    for y in range(16):
        s = address(y)
        brute = set(product(balls.get(s, []), balls.get(s ^ SHIFT, [])))
        decoded = {lifts(y, w) for w in range(16) if valid(y, w)}
        assert brute == decoded
        if brute:
            sizes.append((y, len(brute)))
    assert sizes == list(zip(SUPPORT, (1, 2, 1, 1, 2)))
    # An invertible three-regular eight-site extension spends one at both ends.
    pad = tuple(sum(1 << ((i + j) % 8) for j in range(3)) for i in range(8))
    assert len({syndrome(x, pad) for x in range(256)}) == 256
    assert all(syndrome(1 << i, pad).bit_count() == 3 for i in range(8))
    print("508 paired addresses, pinned", sizes)


def hash_value(y, a):
    # GF(16) reduced by X^4 + X + 1. The constant term translates the bucket.
    z = 0
    while a:
        if a & 1:
            z ^= y
        y = ((y << 1) ^ 19) if y >= 8 else y << 1
        a >>= 1
    return z & 3


@cache
def members(a, b):
    return tuple(y for y in SUPPORT if hash_value(y, a) == b)


def cap_control():
    for i, j in combinations(range(16), 2):
        counts = Counter((hash_value(i, a) ^ b, hash_value(j, a) ^ b)
                         for a, b in product(range(16), range(4)))
        assert len(counts) == 16 and set(counts.values()) == {4}
    global_ok, local_ok = Counter(), Counter()
    for bucket in BUCKETS:
        a, b, slot = bucket.slope, bucket.target, bucket.slot
        cell = members(a, b)
        if slot <= len(cell) <= 2:
            y = cell[slot - 1]
            local_ok[y] += 1
            if all(len(members(a, c)) <= 2 for c in range(4)):
                global_ok[y] += 1
    assert [global_ok[y] for y in SUPPORT] == [12] * 5
    assert [local_ok[y] for y in SUPPORT] == [12, 14, 14, 13, 13]
    print("equal global counts", sorted(global_ok.items()), "local", sorted(local_ok.items()))


def project(code):
    return (code >> 1) & 15


@cache
def verify(bucket, code):
    y = project(code)
    return (bool(code & 1) and hash_value(y, bucket.slope) == bucket.target
            and valid(y, code >> 5))


@cache
def truth(query):
    a, b, slot = query.bucket.slope, query.bucket.target, query.bucket.slot
    k = query.size
    if k == 0:
        return any(len(members(a, c)) > 2 for c in range(4))
    if query.bit is None:
        return len(members(a, b)) >= k
    # Enumerate increasing address tuples. Only the selected lift has a hash pin.
    for selection in combinations(members(a, b), k):
        y = selection[slot - 1]
        for w in range(16):
            seed = query.isolation
            if ((seed >> 4) ^ ((seed & w).bit_count() & 1)) or not valid(y, w):
                continue
            if (1 | (y << 1) | (w << 5)) & (1 << query.bit):
                return True
    return False


def noisy(query):
    return F(3 if truth(query) else 1, 4)


def controls():
    invalid = 0
    for bucket in BUCKETS:
        for seed in SEEDS:
            batch = plan(bucket, 2, 9, [seed])
            replies = list(map(truth, batch))
            result = response(replies, bucket, 2, 9, 1, verify)
            if result is not None:
                assert verify(bucket, result)
                assert project(result) == members(bucket.slope, bucket.target)[bucket.slot - 1]
            for start in range(3, len(replies), 9):
                raw = sum(int(x) << i for i, x in enumerate(replies[start:start + 9]))
                invalid += int(bool(raw & 1) and not verify(bucket, raw))
    # Even dishonest simultaneous answers cannot release a false lift.
    for bucket in BUCKETS:
        for raw in range(512):
            good = verify(bucket, raw)
            assert good == (bool(raw & 1) and project(raw) in members(bucket.slope, bucket.target)
                            and valid(project(raw), raw >> 5))
    assert invalid > 0
    print("invalid nonempty bitwise reconstructions", invalid)


def independent_law(copies, blocks, trials):
    """Independent computation by reply distances and explicit failure recursion."""
    from math import comb
    e = sum(F(comb(copies, i) * 3**(copies-i), 4**copies)
            for i in range(copies//2 + 1, copies + 1))
    def mass(x, length):
        return e**x * (1 - e)**(length - x)

    full = defaultdict(F)
    for bucket in BUCKETS:
        for k in range(bucket.slot, 3):
            tally = Counter()
            for seed in SEEDS:
                p = plan(bucket, 2, 9, [seed])
                base = sum(int(truth(q)) << i for i, q in enumerate(p[:3]))
                start = 3 + 9 * (k - bucket.slot)
                expected = sum(int(truth(q)) << i for i, q in enumerate(p[start:start+9]))
                for y in members(bucket.slope, bucket.target):
                    for w in range(16):
                        if valid(y, w):
                            actual = 1 | (y << 1) | (w << 5)
                            tally[y, (expected ^ actual).bit_count()] += 1
            gate = sum(mass((base ^ i).bit_count(), 3)
                       for i in ((2,) if k == 1 else (4, 6)))
            block = defaultdict(F)
            for (y, flips), count in tally.items():
                block[y] += count * mass(flips, 9) / len(SEEDS)
            reach = gate / len(BUCKETS)
            for _ in range(blocks):
                for y, weight in block.items():
                    full[y] += reach * weight
                reach *= 1 - sum(block.values())
    law = defaultdict(F)
    reach = F(1)
    for _ in range(trials):
        for y, weight in full.items():
            law[y] += reach * weight
        reach *= 1 - sum(full.values())
    assert sum(law.values()) + reach == 1
    return full, law


def check(copies, blocks, trials, reserve):
    one = trial_law(BUCKETS, 2, 9, SEEDS, copies, blocks, noisy, verify, project)
    expected, law = independent_law(copies, blocks, trials)
    assert one == expected
    try:
        normal, rare, tickets = residual(SUPPORT, one, trials, reserve)
    except ValueError as exc:
        assert str(exc) == "insufficient reserve" and (copies, blocks) == (1, 1)
        print("unsafe short correction rejected")
        return
    assert (copies, blocks) != (1, 1)
    assert normal == {y: (1 - F(1, 1 << reserve)) * p for y, p in law.items()}
    assert all(normal[y] + rare * F(tickets[y], sum(tickets.values())) == F(1, 5)
               for y in SUPPORT)
    assert len(set(normal.values())) > 1 and 0 < rare < F(2, 1 << reserve)
    rng = Random(117)
    assert {weighted_draw(tickets, rng) for _ in range(200)} == set(SUPPORT)
    print("copies, blocks, trials", copies, blocks, trials, "rare", float(rare),
          "max ticket bits", max(tickets.values()).bit_length(), "corrected 1/5 each")


if __name__ == "__main__":
    fixture()
    cap_control()
    controls()
    check(1, 1, 128, 5)
    check(15, 7, 16, 5)
