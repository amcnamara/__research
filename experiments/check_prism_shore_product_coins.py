"""Exact tape checks and rational enclosures for two exponential draws."""

from fractions import Fraction
from math import prod
from random import Random

from prism_shore_product_coins import _exp_negative, _log_coin, vacant_product_root


class Tape:
    def __init__(self, steps):
        self.steps = iter(steps)

    def randrange(self, bound):
        expected, choice = next(self.steps)
        assert bound == expected and 0 <= choice < bound
        return choice

    def finished(self):
        assert next(self.steps, None) is None


def log_enclosure(means, power, limit):
    mass = Fraction()
    for index in range(power):
        if index >= len(means):
            tape = Tape([(power, index)])
            assert not _log_coin(None, len(means), power, tape)
            tape.finished()
            continue
        mean = means[index]
        for length in range(1, limit + 1):
            prefix = [(power, index)] + [(3, 1)] * (length - 1) + [(3, 0)]
            for skip in range(1, length):
                tape = Tape(prefix + [(length, skip)])
                assert not _log_coin(None, len(means), power, tape)
                tape.finished()
            for heads in range(length + 1):
                calls = []

                def draw(site):
                    assert site == index
                    calls.append(site)
                    return len(calls) <= heads

                tape = Tape(prefix + [(length, 0)])
                answer = _log_coin(draw, len(means), power, tape)
                tape.finished()
                assert len(calls) == min(heads + 1, length)
                assert answer == (heads == length)
                if answer:
                    mass += Fraction(2 ** (length - 1), 3 ** length * power * length) * mean ** heads
    return mass, mass + Fraction(2, 3) ** limit / (limit + 1)


def exp_partial(probability, terms):
    total = term = Fraction(1)
    for depth in range(1, terms + 1):
        term *= -probability / depth
        total += term
    return total


def check_tapes():
    for heads in range(40):
        prefix = [(trial, 0) for trial in range(1, heads + 2)]
        tape = Tape(prefix)
        outcomes = iter([True] * heads + [False])
        assert _exp_negative(lambda: next(outcomes), tape) == (heads % 2 == 0)
        tape.finished()
        assert next(outcomes, None) is None
        if heads:
            tape = Tape(prefix[:-1] + [(heads + 1, 1)])
            assert _exp_negative(lambda: True, tape) == (heads % 2 == 0)
            tape.finished()
    first_success = [(1, 0), (1, 0), (3, 0), (1, 0)]
    for outcomes, expected in (([True], False), ([False, True], False), ([False, False], True)):
        bits = iter(outcomes)
        tape = Tape([step for bit in outcomes for step in first_success + ([(2, 1)] if bit else [])])
        assert vacant_product_root(lambda _: next(bits), 1, 1, tape) == expected
        tape.finished()
        assert next(bits, None) is None
    assert vacant_product_root(None, 0, 5, None)
    for count, power in ((-1, 1), (0, 0), (2, 1), (1, 2.5)):
        try:
            vacant_product_root(None, count, power, None)
        except ValueError:
            continue
        raise AssertionError("invalid count or power accepted")


def check_products():
    rng = Random(931101)
    for raw, power in (((0,), 1), ((1,), 1), ((1, 1, 1), 3),
                       ((1, 0, Fraction(3, 7)), 4), ((Fraction(1, 2), Fraction(2, 3)), 8)):
        means = tuple(map(Fraction, raw))
        exact = prod(1 - Fraction(2, 3) * mean for mean in means)
        low, high = log_enclosure(means, power, 32)
        lower = exp_partial(high, 13) ** 2
        upper = exp_partial(low, 12) ** 2
        assert lower ** power <= exact <= upper ** power and upper - lower < Fraction(1, 10**6)
        calls = 0

        def scaled(site):
            nonlocal calls
            calls += 1
            mean = means[site]
            return rng.randrange(mean.denominator) < mean.numerator

        samples = 16384
        hits = sum(vacant_product_root(scaled, len(means), power, rng) for _ in range(samples))
        assert lower - Fraction(1, 32) < Fraction(hits, samples) < upper + Fraction(1, 32)
        print("sites, power, product, hits, calls", len(means), power, exact, hits, calls)


if __name__ == "__main__":
    check_tapes()
    check_products()
