"""Signed public placements and exact moments under partial exposure.
Bit one is a negative sign. All position maps are in the standard order.
"""

from fractions import Fraction as Q
from itertools import product

from degree_of_a_common_planted_column_factor import conditional, walsh
from weighted_cut_paths_in_a_planted_tseitin_test import bits, chi, leaf_moment, subsets


def signed_rows(g, flip, *, double=False, sibling=0):
    """One public query at name one, followed by one or two edge lists."""
    for i, t in enumerate(g.stars):
        role = bits(t)
        scope = [j + 2 + g.m * int(double and bool(flip >> j & 1)) for j in role]
        if i == g.defect:
            scope.append(1)
        rhs = ((flip & t).bit_count() if not double else 0) + sibling * (i == g.defect)
        for x in product((0, 1), repeat=len(scope)):
            if (sum(x) + rhs) % 2:
                yield tuple((-1) ** b * j for j, b in zip(scope, x, strict=True))


def smaller_cut(g, live, t):
    candidates = [u for u in g.small if not u & g.close(live)[1] and g.cut[u] & ~live == t]
    return min(candidates, key=int.bit_count)


def component_counts(g, live, u):
    """Classify by contact with exposed edges or the exceptional root."""
    marks = 1 << g.defect
    for i, s in enumerate(g.stars):
        if s & live:
            marks |= 1 << i
    assert marks.bit_count() <= 1 + 2 * live.bit_count()
    special = ordinary = 0
    while u:
        c = u & -u
        while g.cut[c] & ~live:
            adj = g.cut[c] & ~live
            extra = sum(1 << i for i in bits(u ^ c) if g.stars[i] & adj)
            if not extra:
                break
            c |= extra
        boundary = (g.cut[c] & ~live).bit_count()
        assert boundary >= 2
        if c & marks:
            special += 1
        else:
            assert boundary >= 3
            ordinary += 1
        u ^= c
    return special, ordinary


def signed_leaf(g, law, cap, weight, live, a, p):
    """Check all switches. The measured outcome a never depends on the switch.
    Compare the exact signed moment against a direct dot product, then check
    the hypercontractive moment for every restriction of the exposed signs.
    """
    assert p >= 2 and p % 2 == 0
    freq = conditional(weight, live, a)
    if not freq:
        return None
    size = freq[0]
    assert size > 0 and all((t | live).bit_count() <= cap for t in freq)
    density = walsh([law.get(j, 0) for j in range(g.edges + 1)])
    off = g.edges ^ live
    costs = sum((p - 1) ** t.bit_count() * v * v for t, v in freq.items() if t)
    # Only actual residual cuts contribute. Compare the sharper stopping rule.
    cutcost = sum((p - 1) ** t.bit_count() * v * v for t, v in freq.items() if t in g.cuts(live))
    assert cutcost <= costs
    stop = 4 * cutcost <= size * size
    zero = losses = 0
    for start in subsets(live):
        moved = a ^ start
        coeff = {t: v * leaf_moment(law, live, moved, t) for t, v in freq.items()}
        base = coeff[0]
        assert base >= 0
        values = []
        for rest in subsets(off):
            total = sum(v * chi(t, rest) for t, v in coeff.items())
            direct = sum(weight[x | a] * density[(x | a) ^ start ^ rest] for x in subsets(off))
            assert total == direct
            losses += int(total <= 0 and base > 0)
            values.append(total - base)
        if base == 0:
            zero += len(values)
            assert not any(values)
            continue
        assert sum(values) == 0
        norm = sum(abs(y) ** p for y in values)
        assert norm * size**p <= len(values) * (base**p) * (cutcost ** (p // 2))
    if stop:
        assert losses * 2**p <= g.edges + 1 - zero
    return stop, zero, losses, Q(cutcost, size**2)


def directed_bounds(m, d, L):
    """C = max(cube root of m, square root of L) absorbs damaged starts."""
    assert m >= 2**19 and 3 <= d <= m // 512 and 1 <= L <= m // 2**18
    assert 194 * L + d <= m // 256
    assert 2**128 * 2 * 3**256 * 20 <= 2**540 and 389 <= 20**2
    assert 2**540 * 4 * 256 * 162 <= 2**558
    # Sum over all positive compositions and at most 194h answers before cutoff.
    assert 558 - 780 + 1 + 194 <= -27
    assert 1 + 194 < 256
