"""Check a whole parity flat by solving separately for every genuine assignment.

For each assignment the set of shifts preserving all its necessary
permissions is affine. Its only possible member must be zero.
"""

from math import comb
from random import Random

from paying_for_both_affine_operands_of_one_sat_test import bits, missed, public


def force_zero(basis, coordinate):
    """Intersect a space of differences with one homogeneous equation."""
    pivot = next((b for b in basis if b >> coordinate & 1), None)
    if pivot is None:
        return basis
    return [b ^ pivot if b >> coordinate & 1 else b for b in basis if b != pivot]


def all_assignments(corners, origin, basis):
    # Bit 0 holds the extension column. The other bits are the unknowns.
    def rows(j):
        return ((origin >> j) & 1) | sum(
            ((u >> j) & 1) << (i + 1) for i, u in enumerate(basis)
        )

    cols = [rows(j) for j in range(max(x.bit_length() for x in corners))]
    accepted = 0
    for c in corners:
        pivots = {}
        for j in bits(c):
            r = cols[j]
            while r > 1 and r.bit_length() in pivots:
                r ^= pivots[r.bit_length()]
            if r == 1:
                break
            if r:
                pivots[r.bit_length()] = r
        else:
            assert len(pivots) == len(basis) and not origin & c
            accepted += 1
    assert accepted >= 1
    return accepted


def check(v):
    rng = Random(18591859)
    n = 8 * comb(v, 3)
    full = (1 << n) - 1
    corners = [missed(v, z) for z in range(1 << v)]
    low, high = 0, 0
    sizes = set()
    for q in [1, 9, 72, n // 3, n // 2, n - 23, n - 8, n]:
        for mode in range(3):
            if mode == 0:
                piv = (1 << q) - 1
            elif mode == 1:
                piv = sum(1 << i for i in rng.sample(range(n), q))
            else:
                # Each all-positive clause comes first. Follow these
                # with the other seven full sign classes.
                piv = sum(
                    1 << i
                    for i in sorted(range(n), key=lambda i: i % 8, reverse=True)[:q]
                )
            k = (q + 7) // 8
            sizes.add(k)
            counts = [(c & piv).bit_count() for c in corners]
            apt = [a for a, f in enumerate(counts) if f >= k]
            guarded = max(counts) >= k + 7 * ((v + 2) // 3)
            if guarded:
                a = counts.index(max(counts))
            else:

                def gradient(a, counts=counts):
                    return sum(
                        (counts[a] - counts[a ^ (1 << j)]) ** 2 for j in range(v)
                    )

                a = min(apt, key=gradient)
            c = corners[a]
            # Independent dense perturbations in all nonpivot columns.
            basis = [(1 << i) | (rng.getrandbits(n) & ~piv) for i in bits(c & piv)]
            if guarded:
                high += 1
                origin = full ^ c
                for start in range(0, v, 3):
                    names = [(start + i) % v + 1 for i in range(3)]
                    pos = public(v, tuple(sorted(names)))
                    for j in range(pos - 7, pos + 1):
                        if origin >> j & 1:
                            basis = force_zero(basis, j)
                assert len(basis) >= k
            else:
                low += 1
                # Exact union bound over all competitors. A first zero
                # on a pivot kills the entire system of shifts at once.
                risk = 0
                for competitor in corners:
                    if competitor == c or competitor & piv & ~c:
                        continue
                    loss = (c & piv & ~competitor).bit_count()
                    fresh = (competitor & ~c).bit_count()
                    assert loss == counts[a] - (competitor & piv).bit_count()
                    risk += 1 << (n + loss - fresh)
                assert risk < 1 << n
                origin = (piv | rng.getrandbits(n)) & ~c
            assert all_assignments(corners, origin, basis[:k]) == 1
    print(
        "assignments, random, planted, dimensions",
        len(corners),
        low,
        high,
        sorted(sizes),
    )


if __name__ == "__main__":
    for v in (9, 10, 11):
        check(v)
