"""Period completions, a total collision relation, and its literal verification."""

from itertools import combinations, product


def possible_periods(domain_size, sites):
    differences = {x ^ y for x, y in combinations(sites, 2)}
    return set(range(1, domain_size)) - differences


def coset_representatives(domain_size, period):
    return [x for x in range(domain_size) if x < (x ^ period)]


def axes(dimension):
    split = dimension // 2
    return set(range(1 << split)) | {
        x << split for x in range(1 << (dimension - split))}


def collision_name(read, x, y):
    """Convert a verified collision to a period or a checked fallback pair."""
    if x == y or read(x) != read(y):
        raise ValueError("a collision requires two different sites with equal images")
    period = x ^ y
    if read(0) == read(period):
        return (period,)
    return tuple(sorted((x, y)))


def verified(read, domain_size, name):
    if len(name) == 1:
        period, = name
        return 0 < period < domain_size and read(0) == read(period)
    if len(name) == 2:
        x, y = name
        return (0 <= x < y < domain_size and read(x) == read(y)
                and read(0) != read(x ^ y))
    return False


def bit_checks(width, fallback):
    """Three-literal checks on the returned words; an unequal bit is supplied."""
    # The first two words must be equal. A repeated binary clause is padded by
    # one free site in both signs. Fallback adds inequality at a named bit of
    # two additional words, exposed here as two individual input sites.
    equal_pairs = [(j + 1, width + j + 1) for j in range(width)]
    binary = [(a, -b) for a, b in equal_pairs] + [(-a, b) for a, b in equal_pairs]
    if fallback:
        a, b = 2 * width + 1, 2 * width + 2
        binary.extend(((a, b), (-a, -b)))
    pad = 2 * width + 3
    return [(*row, sign * pad) for row, sign in product(binary, (1, -1))]
