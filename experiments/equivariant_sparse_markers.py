"""One-sided markers from independent parity tests on a cycle."""

from fractions import Fraction


def markers(raw):
    """Return the marker bits. Rows of raw are indexed by radii L, L/2, ..., 2."""
    if not raw:
        raise ValueError("supply at least the radius-two row")
    length = len(raw[0])
    radius = 1 << len(raw)
    if length <= 2 * radius:
        raise ValueError("the two windows must be disjoint and exclude the site")
    marked = [False] * length
    covered = [False] * length
    for row in raw:
        if len(row) != length or any(bit not in (0, 1) for bit in row):
            raise ValueError("each radius needs one binary candidate per site")
        prefix = [0]
        for bit in list(row[-2 * radius:]) + list(row):
            prefix.append(prefix[-1] ^ bit)
        for i, bit in enumerate(row):
            if bit and not covered[i]:
                marked[i] = True
            left = prefix[i] ^ prefix[i + radius]
            right = prefix[i + radius] ^ prefix[i + 2 * radius]
            covered[i] |= bool(left or right)
        radius //= 2
    return tuple(int(mark or not suppressed) for mark, suppressed in zip(marked, covered))


def density(radius):
    """Exact single-site probability for independent Bernoulli(1/R) candidate rows."""
    if type(radius) is not int or radius < 1 or radius & (radius - 1):
        raise ValueError("expected a positive dyadic radius")
    probability = Fraction(1)
    scale = 2
    while scale <= radius:
        candidate = Fraction(1, scale)
        even = (1 + (1 - 2 * candidate)**scale) / 2
        probability = candidate + (1 - candidate) * even**2 * probability
        scale *= 2
    return probability
