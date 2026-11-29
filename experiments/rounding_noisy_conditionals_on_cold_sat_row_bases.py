"""Build a feasible named profile from bounded-error, individually retuned cold rows."""

from fractions import Fraction

from grouped_tree_selection import insert
from synthesizing_pauli_clause_updates import binary_system, parity


COLD = Fraction(1, 256)
ERROR = Fraction(3, 2500)
GUARD = Fraction(1, 1 << 17)


def lower_interval_coin(estimate, radius):
    """Normalize the two certified lower endpoints of a Bernoulli interval."""
    estimate = min(Fraction(1), max(Fraction(0), Fraction(estimate)))
    if not 0 <= radius < Fraction(1, 2):
        raise ValueError("a probability interval needs radius below one half")
    one = max(Fraction(0), estimate - radius)
    zero = max(Fraction(0), 1 - estimate - radius)
    return one / (one + zero)


def coin_draw(probability, rng):
    return int(rng.randrange(probability.denominator) < probability.numerator)


def controlled_factors(signs, pins, pin_exponent, address=None, tilt=Fraction(1)):
    """Combine the original cold weights, finite prefix penalties and one odds tilt."""
    if tilt <= 0 or pin_exponent < 0 or address in pins:
        raise ValueError("the addressed row must be unpinned and the tilt positive")
    penalty = Fraction(1, 1 << pin_exponent)
    factors = []
    for i, sign in enumerate(signs):
        weight = COLD
        if i in pins:
            bit = pins[i]
            if bit not in (0, 1):
                raise ValueError("the prefix records binary failure labels")
            weight = weight / penalty if bit else weight * penalty
        if i == address:
            weight *= tilt
        if weight > 1:
            sign, weight = sign ^ 1, 1 / weight
        factors.append((sign, weight))
    return factors


def read_tilted(signs, pins, pin_exponent, address, tilt, reader):
    factors = controlled_factors(signs, pins, pin_exponent, address, tilt)
    answer = Fraction(reader(factors, address))
    return 1 - answer if factors[address][0] != signs[address] else answer


def basis_addresses(rows):
    pivots = {}
    return [i for i, mask in enumerate(rows) if insert(pivots, mask)]


def profile_from_row_coins(rows, signs, names, gauge, reader, rng, choose_coin):
    """Use one chosen Bernoulli transition per independent row, then lift the canonical profile."""
    if len(signs) != len(rows) or any(b not in (0, 1) for b in signs):
        raise ValueError("supply one original target bit per received row")
    if gauge < 0 or gauge.bit_length() > names or any(row < 0 or row.bit_length() > names for row in rows):
        raise ValueError("every scope and gauge must use the supplied names")
    translated = [b ^ parity(mask & gauge) for mask, b in zip(rows, signs, strict=True)]
    pins = {}
    for address in basis_addresses(rows):
        probability = choose_coin(translated, pins, address, reader)
        pins[address] = coin_draw(probability, rng)
    equations = [(rows[i], signs[i] ^ bit) for i, bit in pins.items()]
    word, _ = binary_system(equations, names)
    if word is None:
        raise ArithmeticError("an independent row prefix must admit a site realization")
    return word, pins


def pinned_profile(rows, signs, names, gauge, reader, rng):
    """Ask one finite-strength marginal per independent row."""
    def choose_coin(translated, pins, address, observe):
        estimate = read_tilted(translated, pins, 17*(len(pins)+1), address, 1, observe)
        return lower_interval_coin(estimate, ERROR+2*GUARD)

    return profile_from_row_coins(rows, signs, names, gauge, reader, rng, choose_coin)
