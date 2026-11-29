"""Perfect finite-sector selection from reversible pair acceptances and a uniform target."""

from fractions import Fraction
from math import ceil


def forward_block(count, steps, accept, rng):
    """Return the composed image of every origin, evaluating only reachable sources."""
    if count < 1 or steps < 0:
        raise ValueError("expected a positive sector count and nonnegative block length")
    origins = [(i, [i]) for i in range(count)]
    for _ in range(steps):
        target = rng.randrange(count)
        arrivals = []
        following = []
        for source, group in origins:
            if source == target or accept(source, target):
                arrivals.append(group)
            else:
                following.append((source, group))
        if arrivals:
            # Only the smaller lists move. Each copied origin at least doubles
            # its containing list size before it can be copied again.
            largest = max(arrivals, key=len)
            for group in arrivals:
                if group is not largest:
                    largest.extend(group)
            following.append((target, largest))
        origins = following

    image = [0]*count
    for state, group in origins:
        for start in group:
            image[start] = state
    return tuple(image)


def sector_from_past(count, accept, rng, *, favorable_rate=Fraction(1,16)):
    """Sample the stationary sector with a certified directional acceptance floor.

    The uniform-target kernel must satisfy detailed balance for the desired law.
    Each pair must have one direction of rate >= favorable_rate. Each call is fresh.
    """
    if count < 1:
        raise ValueError("expected at least one sector")
    favorable_rate = Fraction(favorable_rate)
    if not 0 < favorable_rate <= 1:
        raise ValueError("expected a favorable acceptance rate in (0,1]")
    if count == 1:
        return 0
    steps = ceil(4*count/favorable_rate)
    suffix = forward_block(count, 1, accept, rng)
    while any(label != suffix[0] for label in suffix):
        older = forward_block(count, steps, accept, rng)
        suffix = tuple(suffix[label] for label in older)
    return suffix[0]
