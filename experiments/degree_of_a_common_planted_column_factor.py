"""Integer Walsh tests for the common-degree condition on planted trials."""

from fractions import Fraction as Q

from weighted_cut_paths_in_a_planted_tseitin_test import leaf_moment, subsets


def walsh(values):
    """Unnormalized. Transform twice to multiply by the number of words."""
    out = list(values)
    stride = 1
    while stride < len(out):
        for b in range(0, len(out), 2 * stride):
            for j in range(b, b + stride):
                x, y = out[j], out[j + stride]
                out[j], out[j + stride] = x + y, x - y
        stride *= 2
    return out


def image_map(order):
    out = [0]
    for j in order:
        out.extend([z | (1 << j) for z in out])
    return out


def degree(fourier):
    return max((t.bit_count() for t, c in enumerate(fourier) if c), default=-1)


def high_dimension(factors, d):
    """Dimension of the span modulo degree d via exact row reduction."""
    pivots = {}
    for f in factors:
        entry = {j: Q(c) for j, c in enumerate(walsh(f)) if c and j.bit_count() > d}
        while entry:
            j = min(entry)
            if j not in pivots:
                pivots[j] = {k: v / entry[j] for k, v in entry.items()}
                break
            scale = entry[j]
            for k, v in pivots[j].items():
                entry[k] = entry.get(k, 0) - scale * v
                if not entry[k]:
                    del entry[k]
    return len(pivots)


def conditional(values, live, answer):
    assert not (answer & ~live)
    take = [v if x & live == answer else 0 for x, v in enumerate(values)]
    spectrum = walsh(take)
    return {s: spectrum[s] for s in subsets((len(values) - 1) ^ live) if spectrum[s]}


def cylinder_receipt(g, law, cap, values, live, answer, d):
    """Check the stop inequality as an integer cut sum. A null event under
    the factor is different from zero mass under the separating functional.
    """
    assert live.bit_count() + d <= cap and min(values) >= 0
    freq = conditional(values, live, answer)
    mass = leaf_moment(law, live, answer, 0)
    assert mass >= 0 and all(t.bit_count() <= d for t in freq)
    if not freq:
        return 0, mass, True, 0
    size = freq[0]
    assert size > 0
    level = [0] * (d + 1)
    value = mass * size
    cost = 0
    for t, c in freq.items():
        if not t:
            continue
        k = t.bit_count()
        level[k] += c * c
        a = leaf_moment(law, live, answer, t)
        assert abs(a) <= mass
        if t in g.cuts(live):
            cost += abs(c)
        else:
            assert not a
        value += c * a
    assert sum(level) + size**2 <= 9**d * size**2
    for k in range(1, d + 1):
        assert k**k * level[k] <= (81 * d) ** k * size**2
    assert abs(value - size * mass) <= mass * cost
    return size, mass, cost <= size, value


def scales(m, z, d):
    assert m >= 2**19 and z >= 1 and 3 <= d <= m // 512
    cap = m // 256
    budget = m // 2**18
    assert d + 194 * budget <= cap
    assert 536 + 4 - 2**24 * z <= -(2**23) * z
    length = m * z
    assert length + 2 * m - 2**23 * z * budget <= -8 * length
    return length
