"""Exact product contests with fixed-size or inverse-binomial rational pilots."""

from fractions import Fraction
from math import prod

from exact_selection_from_products_of_local_coins import ProductMenu


def calibrate_ratios(estimates):
    """Return rational local odds multipliers with product one, in the given order."""
    ratios = tuple(Fraction(value) for value in estimates)
    if any(value <= 0 for value in ratios):
        raise ValueError("estimated odds must be positive")
    length = len(ratios)
    if not length:
        return ()
    total = prod(ratios)
    exponent = total.numerator.bit_length() - total.denominator.bit_length()
    two = Fraction(2)
    if two**exponent > total:
        exponent -= 1
    # The floor differences distribute the integral power over the period.
    # The last position receives the remaining factor in [1,2).
    multipliers = []
    previous = 0
    for end, ratio in enumerate(ratios, 1):
        current = end * exponent // length
        multipliers.append(two**(current - previous) / ratio)
        previous = current
    multipliers[-1] *= total / two**exponent
    return tuple(multipliers)


def _inverse_binomial(coin, successes, rng):
    attempts = hits = 0
    while hits < successes:
        attempts += 1
        hits += coin(rng)
    return Fraction(successes - 1, attempts - 1)


def _pilot_estimates(row, rng, inverse_binomial):
    length = len(row)
    if inverse_binomial:
        return tuple(_inverse_binomial(coin, length+1, rng) for coin in row)
    return tuple(Fraction(1 + sum(coin(rng) for _ in range(length)), length+2)
                 for coin in row)


def _pair_multipliers(first, second):
    return calibrate_ratios(a/b for a, b in zip(first, second, strict=True))


def _choose_first(multiplier, rng):
    # Compare a fair binary fraction to the rational side probability.
    # Each undecided bit halves the probability of needing another.
    numerator = multiplier.numerator
    denominator = numerator + multiplier.denominator
    while 0 < numerator < denominator:
        numerator *= 2
        if rng.getrandbits(1):
            numerator -= denominator
    return numerator >= denominator


def _walk(left, right, multipliers, rng):
    length = len(left)
    if not length:
        return bool(rng.getrandbits(1))
    position = 0
    while -length < position < length:
        i = position % length
        if _choose_first(multipliers[i], rng):
            if left[i](rng):
                position += 1
        elif right[i](rng):
            position -= 1
    return position == length


class _Deadline(Exception):
    pass


def rational_product_contest(left, right, rng, *, inverse_binomial=False, deadline=None):
    """Compare products, returning None if the total input-toss budget expires.

    The default pilots take L tosses from each coin. Inverse-binomial pilots wait
    for L+1 heads per coin. The deadline includes both the pilots and the walk.
    """
    if len(left) != len(right):
        raise ValueError("product lengths differ")
    if deadline is not None:
        if type(deadline) is not int or deadline < 0:
            raise ValueError("deadline must be a nonnegative integer")
        remaining = deadline

        def metered(coin):
            def toss(source):
                nonlocal remaining
                if remaining == 0:
                    raise _Deadline
                remaining -= 1
                return coin(source)
            return toss

        left = tuple(metered(coin) for coin in left)
        right = tuple(metered(coin) for coin in right)
    try:
        first = _pilot_estimates(left, rng, inverse_binomial)
        second = _pilot_estimates(right, rng, inverse_binomial)
        multipliers = _pair_multipliers(first, second)
        return _walk(left, right, multipliers, rng)
    except _Deadline:
        return None


class RationalProductMenu(ProductMenu):
    """Reuse row pilots and pair calibrations in the backward coupling."""

    def __init__(self, rows, *, inverse_binomial=False):
        super().__init__(rows)
        self._inverse_binomial = inverse_binomial
        self._estimates = {}
        self._multipliers = {}

    def _first_wins(self, a, b, rng):
        if (a, b) not in self._multipliers:
            for i in (a, b):
                if i not in self._estimates:
                    self._estimates[i] = _pilot_estimates(self.rows[i], rng, self._inverse_binomial)
            self._multipliers[a, b] = _pair_multipliers(self._estimates[a], self._estimates[b])
        return _walk(self.rows[a], self.rows[b], self._multipliers[a, b], rng)
