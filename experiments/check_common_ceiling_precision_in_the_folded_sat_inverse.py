"""Check ceiling surplus on ordered and folded proper inner atoms using exact arithmetic."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import ceil


NOISE = ((Fraction(1, 3), Fraction(1, 8)), (Fraction(2, 3), Fraction(1, 32)))
DELTA = max(rate for _, rate in NOISE)
RHO = Fraction(1, 16)
FULL = (1 << 8) - 1
CHART = FULL ^ 1  # The forbidden assignment is 000.


def signed_mask(mask, domain):
    complement = mask ^ domain
    return mask + 1 if mask < complement else -(complement + 1)


def unfold(literal, domain):
    mask = abs(literal) - 1
    return mask if literal > 0 else mask ^ domain


def submasks(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current - 1) & mask


def token(a, b, swap, reverse):
    pairs = [(a, b)]
    if swap:
        pairs.append((b, a))
    if reverse:
        pairs.extend([(-x, -y) for x, y in pairs])
    return min(pairs)


def raw_atoms(domain, positive):
    designated = sum(1 << x for x in range(8) if x & 1)
    forced = domain & (designated if positive else FULL ^ designated)
    optional = domain ^ forced
    weights = {}
    for j, (level_mass, rate) in enumerate(NOISE):
        for flips in submasks(optional):
            shift = forced | flips
            if (shift & CHART) in (0, CHART):
                continue
            probability = (level_mass * rate ** flips.bit_count()
                           * (1 - rate) ** (optional.bit_count() - flips.bit_count())
                           / (1 << domain.bit_count()))
            for first in submasks(domain):
                second = first ^ shift
                key = j, signed_mask(first, domain), signed_mask(second, domain)
                weights[key] = probability
    return weights, forced, optional


def group_atoms(weights, level_tag, swap, reverse, source_domain, output_domain):
    grouped = defaultdict(Fraction)
    for (j, a, b), probability in weights.items():
        left = signed_mask(unfold(a, source_domain) & output_domain, output_domain)
        right = signed_mask(unfold(b, source_domain) & output_domain, output_domain)
        pair = token(left, right, swap, reverse)
        grouped[(j if level_tag else None, *pair)] += probability
    return dict(grouped)


def check_ceiling():
    tables = cases = erased_tokens = 0
    originals = {}
    for positive in (False, True):
        chart_atoms, _, _ = raw_atoms(CHART, positive)
        for domain in (CHART, FULL):
            source, forced, optional = raw_atoms(domain, positive)
            o = optional.bit_count()
            for level_tag, swap, reverse in product((False, True), repeat=3):
                counts = group_atoms(source, level_tag, swap, reverse, domain, domain)
                projection = group_atoms(counts, level_tag, swap, reverse, domain, CHART)
                direct = group_atoms(chart_atoms, level_tag, swap, reverse, CHART, CHART)
                assert projection == direct
                smallest = min(counts.values())
                multiplier = ceil(1 / (RHO * smallest)) + 7
                rounded = {k: Fraction(ceil(multiplier * v), multiplier) for k, v in counts.items()}
                assert all(value <= rounded[k] <= (1 + RHO) * value for k, value in counts.items())

                # Spare an optional chart entry. On the full table the other optional bits also flip.
                spare = (optional & CHART) & -(optional & CHART)
                shift = forced | (optional ^ spare)
                assert (shift & CHART) not in (0, CHART)
                for j in (range(len(NOISE)) if level_tag else (None,)):
                    w = NOISE[j][0] if level_tag else Fraction(1)
                    pair = token(signed_mask(0, domain), signed_mask(shift, domain), swap, reverse)
                    rare = counts[j, *pair]
                    assert rare <= 4 * w * DELTA ** (o - 1) / (1 << domain.bit_count())
                    block = [k for k in counts if k[0] == j]
                    assert len(block) <= 1 << (domain.bit_count() + o)
                    excess = sum(rounded[k] - counts[k] for k in block)
                    assert excess <= w * 4 * RHO * 2 ** o * DELTA ** (o - 1)
                    cases += 1
                tables += 1
                if domain == CHART and not level_tag and swap and not reverse:
                    originals[positive] = counts

    # Use one common multiplier across both signs, then delete whole tokens within its surplus.
    smallest = min(min(table.values()) for table in originals.values())
    multiplier = ceil(1 / (RHO * smallest)) + 7
    rounded_controls = {
        side: {k: ceil(multiplier * v) for k, v in table.items()}
        for side, table in originals.items()
    }
    mass = {side: sum(table.values()) for side, table in rounded_controls.items()}
    heavy = max(mass, key=mass.get)
    surplus = mass[heavy] - mass[not heavy]
    bound = DELTA ** 3 + 4 * RHO * 2 ** 3 * DELTA ** 2
    assert Fraction(surplus, multiplier) <= bound
    remaining = surplus
    removed = Fraction()
    for key, count in sorted(rounded_controls[heavy].items(), key=lambda item: item[1]):
        if count > remaining:
            break
        remaining -= count
        removed += originals[heavy][key]
        erased_tokens += 1
    assert 0 < erased_tokens and removed <= Fraction(surplus, multiplier)

    true_masses = {side: sum(table.values()) for side, table in originals.items()}
    two_sided = (1 + RHO) * true_masses[True] - (1 - RHO) * true_masses[False]
    assert two_sided > bound
    return tables, cases, erased_tokens, Fraction(surplus, multiplier), two_sided


def check_registered_bound():
    # log2 exponent of the bound on 35^u(c+kappa), valid at every rho <= 1.
    def exponent(u):
        return 6 * u + 28 - 24 * 3 ** u
    assert exponent(4) == -1892
    for u in range(4, 101):
        assert exponent(u + 1) - exponent(u) == 6 - 48 * 3 ** u
        assert exponent(u) < -51
    delta = Fraction(1, 2 ** 25)
    for u in range(4, 8):
        n = 3 ** u
        exact = 35 ** u * (delta ** n + 4 * (2 * delta) ** n / delta)
        assert exact < Fraction(2) ** exponent(u) < delta ** 2 / 2


if __name__ == "__main__":
    tables, cases, erased, ceiling, tilted = check_ceiling()
    check_registered_bound()
    print("Folded/full atom tables, tagged or mixed arm checks, fully erased tokens:", tables, cases, erased)
    print("Common-ceiling and two-sided surplus on the same two proper arms:", ceiling, tilted)
    print("Registered d*xi < 2^(-1892) at u=4; the bound decreases at every larger repetition.")
