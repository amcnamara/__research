"""Compare a marked Gibbs law and syndrome-preserving emission on seven Fano masks.

The masks are the primary four-site comparisons of one physical Fano plane.
Repeating them gives a finite collision control with only eight syndromes.
"""

from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product


MASKS = tuple(
    sum(1 << (site - 1) for site in range(1, 8) if (site & point).bit_count() % 2)
    for point in range(1, 8)
)


def exact_fiber_check(denominator, gauge):
    """Enumerate every Fourier error string for t = 1/denominator."""
    mass = [Fraction(0) for _ in range(128)]
    amplitude = [0] * 128
    for label in range(128):
        syndrome = 0
        for j, mask in enumerate(MASKS):
            if label & (1 << j):
                syndrome ^= mask
        sign = -1 if (syndrome & gauge).bit_count() % 2 else 1
        coefficient = sign * denominator ** (7 - label.bit_count())
        amplitude[syndrome] += coefficient
        mass[syndrome] += Fraction(coefficient**2, (denominator**2 + 1) ** 7)

    active = [i for i, value in enumerate(mass) if value]
    assert len(active) == 8 and sum(mass) == 1
    norm = sum(value**2 for value in amplitude)
    cap = min(mass[i] * norm / amplitude[i]**2 for i in active if amplitude[i])
    ratio = Fraction(denominator - 1, denominator + 1)
    amplitude_ratio = ratio**4
    character = Fraction(denominator**2 - 1, denominator**2 + 1) ** 4
    expected_cap = min(
        (1 + 7*character) * (1 + 7*amplitude_ratio**2) / (1 + 7*amplitude_ratio)**2,
        (1 - character) * (1 + 7*amplitude_ratio**2) / (1 - amplitude_ratio)**2,
    )
    assert cap == expected_cap
    for word in range(128):
        failures = sum(((mask & (word ^ gauge)).bit_count() % 2) for mask in MASKS)
        value = sum((-1)**((word & i).bit_count() % 2) * amplitude[i] for i in active)
        assert value == (denominator + 1)**(7 - failures) * (denominator - 1)**failures


def repeated_law(t, repeats, split):
    """Return zero-label probability, ideal hit, best actual hit, and exact-state cap."""
    ratio = (1 - t) / (1 + t)
    amplitude_ratio = ratio ** (4 * repeats)
    root_ratio = ratio ** (Decimal(1) / split)
    local = (1 - root_ratio) / (1 + root_ratio)
    p = local**2 / (1 + local**2)

    # Each nontrivial character sees four of seven masks. Inverting the eight
    # characters gives the same probability for each nonzero syndrome.
    character = (1 - 2*p) ** (4 * repeats * split)
    mass = (1 - character) / 8
    ideal_hit = 1 / (1 + 7*amplitude_ratio**2)
    zero_label = (1 - p) ** (7 * repeats * split)

    # For passing exteriors, every syndrome phase can be aligned. The triangle
    # inequality is attained by a separate garbage rotation within each fiber.
    emitted_hit = ((1 - 7*mass).sqrt() + 7*mass.sqrt())**2 / 8
    if t == 0:
        heralding_cap = Decimal(1)
    else:
        heralding_cap = min(
            8 * (1 - 7*mass) / (ideal_hit * (1 + 7*amplitude_ratio)**2),
            8 * mass / (ideal_hit * (1 - amplitude_ratio)**2),
        )
    return zero_label, ideal_hit, emitted_hit, heralding_cap


def check():
    assert all(m.bit_count() == 4 for m in MASKS)
    gauges = (0, 1, 9, 31)
    for gauge in gauges:
        losses = [
            sum((m & (word ^ gauge)).bit_count() % 2 for m in MASKS)
            for word in range(128)
        ]
        assert (losses.count(0), losses.count(4)) == (16, 112)
    for denominator, gauge in product((2, 3, 7, 98304), gauges):
        exact_fiber_check(denominator, gauge)

    with localcontext() as context:
        context.prec = 70
        repeats = 32768
        t = Decimal(1) / 98304
        uniform = repeated_law(Decimal(0), repeats, 1)
        direct = repeated_law(t, repeats, 1)
        split = repeated_law(t, repeats, 2**24)
        assert uniform == (1, Decimal("0.125"), Decimal("0.125"), 1)
        assert direct[1] == split[1] > Decimal("0.96730")
        assert direct[0] > Decimal("0.999976") and split[0] > Decimal("0.999999999998")
        assert Decimal("0.1282402") < direct[2] < Decimal("0.1282403")
        assert Decimal("0.1250007") < split[2] < Decimal("0.1250008")
        assert Decimal("3.2387e-5") < direct[3] < Decimal("3.2388e-5")
        assert Decimal("1.9304e-12") < split[3] < Decimal("1.9305e-12")
        print("Zero-label probability, ideal hit, best emitted hit, heralding cap")
        for name, values in (("t=0", uniform), ("direct", direct), ("split", split)):
            print(name, *(format(value, ".12g") for value in values))


if __name__ == "__main__":
    check()
