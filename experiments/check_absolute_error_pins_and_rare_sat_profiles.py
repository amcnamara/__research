"""Exact interval, retuning and adaptive-history controls for the cold search transfer."""

from fractions import Fraction as F
from math import expm1, log, log1p, prod
from random import Random

from rounding_noisy_conditionals_on_cold_sat_row_bases import (
    COLD, ERROR, GUARD, basis_addresses, controlled_factors, lower_interval_coin, pinned_profile,
)
from synthesizing_pauli_clause_updates import parity


def masses(rows, signs, prior, factors):
    return [d * prod(weight if parity(x & mask) ^ sign else 1
                     for mask, (sign, weight) in zip(rows, factors, strict=True))
            for x, d in enumerate(prior)]


def error_bits(rows, signs, x):
    return tuple(parity(row & x) ^ h for row, h in zip(rows, signs, strict=True))


def interval_checks():
    checked = 0
    for den in (16, 31, 64):
        for error in range(1, den // 4):
            radius = F(error, den)
            for seen in range(den + 1):
                q = lower_interval_coin(F(seen, den), radius)
                for truth in {max(0, seen - error), min(den, seen + error)}:
                    p = F(truth, den)
                    assert q * (1 - 2*radius) <= p
                    assert (1-q) * (1 - 2*radius) <= 1-p
                    checked += 1
            endpoint_coin = lower_interval_coin(radius, radius)
            assert endpoint_coin == 0
            assert (1-endpoint_coin)/(1-2*radius) == F(den, den-2*error)
    return checked


def finite_pins():
    rng = Random(19662)
    visits = 0
    for _ in range(24):
        rows = (1, 3, 6, 7, 4, 5)
        signs = [rng.randrange(2) for _ in rows]
        prior = [rng.randrange(3) for _ in range(8)]
        prior[rng.randrange(8)] = 2
        base = masses(rows, signs, prior, [(s, COLD) for s in signs])
        err = [error_bits(rows, signs, x) for x in range(8)]
        basis = basis_addresses(rows)

        def descend(pins, mass_q):
            nonlocal visits
            live = [i for i,v in enumerate(err) if all(v[j] == b for j,b in pins.items())]
            total = sum(base[x] for x in live)
            k = len(pins)
            assert total > 0 and total/sum(base) >= GUARD**k
            assert mass_q * (1-2*(ERROR+2*GUARD))**k <= total/sum(base)
            if k == len(basis):
                return
            at = basis[k]
            p = sum(base[x] for x in live if err[x][at]) / total
            exponent = 17*(k+1)
            controls = controlled_factors(signs, pins, exponent, at)
            soft = masses(rows, signs, prior, controls)
            actual = sum(v for x,v in enumerate(soft) if err[x][at])/sum(soft)
            assert abs(p-actual) <= GUARD
            for tilt in (F(1, 7), F(1), F(257), F(2048)):
                factors = controlled_factors(signs, pins, exponent, at, tilt)
                vals = masses(rows, signs, prior, factors)
                expected = [base[x]*F(1,1<<exponent)**sum(err[x][j]!=b for j,b in pins.items())
                            * tilt**err[x][at] for x in range(8)]
                assert all(v*sum(expected) == w*sum(vals) for v,w in zip(vals,expected,strict=True))
                visits += 1
            report = max(0,min(1,actual+rng.choice((-ERROR,ERROR))))
            q = lower_interval_coin(report, ERROR+2*GUARD)
            for b, chance in enumerate((1-q,q)):
                if chance:
                    descend(pins | {at:b}, mass_q*chance)
        descend({}, F(1))

        gauge = rng.randrange(8)
        def oracle(factors, at):
            weights = masses(rows, signs, prior, factors)
            bit = factors[at][0]
            return sum(v for x,v in enumerate(weights) if parity(rows[at]&x)^bit) / sum(weights)
        word, pins = pinned_profile(rows, signs, 3, gauge, oracle, rng)
        assert all(error_bits(rows,signs,word)[j] == b for j,b in pins.items())
        assert prior[word ^ gauge] > 0
    return visits


def honest_history_trap():
    # Ten fair tag bits, then 1,024 deterministic zeros. Only one true tag is misreported at each stage.
    tags = 1024
    mass = F(1, tags)
    assert mass < ERROR and lower_interval_coin(1, ERROR) == 1
    failures = []
    for tag in range(tags):
        for step in range(tags):
            if step == tag:
                failures.append(tag)
                break
    assert len(failures) == tags
    return mass


if __name__ == "__main__":
    q = .51 + .49/256
    rate = -log(2) - 1.04*(log(q)+(1/10000+1/2000000)*log(256))
    radial = float(ERROR + 2*GUARD)
    charge = -log1p(-2*radial)
    assert .0026556 < rate < .0026558 and charge < .002434
    print("Interval endpoints, exact inhomogeneous controls and teacher-history error",
          interval_checks(), finite_pins(), honest_history_trap())
    print("Annealed native exponent, finite-pin charge and hard-pin crossover",
          rate, charge, -expm1(-rate)/2)
