"""Exact root of a vacancy product given fresh scaled occupancy coins."""


def _log_coin(occupied_scaled, count, power, rng):
    """Mean minus the log of the vacancy product divided by twice the power."""
    index = rng.randrange(power)
    if index >= count:
        return False
    length = 1
    while rng.randrange(3):
        length += 1
    if rng.randrange(length):
        return False
    return all(occupied_scaled(index) for _ in range(length))


def _exp_negative(coin, rng):
    """Return a Bernoulli draw with mean exp(-E[coin()])."""
    trial = 1
    while rng.randrange(trial) == 0 and coin():
        trial += 1
    return trial % 2 == 1


def vacant_product_root(occupied_scaled, count, power, rng):
    """Sample the power-th root of the product of count vacancy probabilities.

    occupied_scaled(index) supplies a fresh bit of mean 3/2 times the conditional
    probability that site index is occupied, given that earlier sites are vacant.
    Indices start at zero. The caller supplies an independent uniform randrange
    interface and a positive integer power at least count.
    """
    if type(count) is not int or type(power) is not int or count < 0 or power < max(1, count):
        raise ValueError("expected a nonnegative count and a positive power at least count")
    if not count:
        return True

    def log_coin():
        return _log_coin(occupied_scaled, count, power, rng)

    return _exp_negative(log_coin, rng) and _exp_negative(log_coin, rng)
