"""Check the physical correction constant and killed-sector comparisons on exact finite flows."""

from fractions import Fraction as F
from itertools import product
from math import log
from random import Random


def invariant_cycles(states, mass, rng):
    # Each directed three-cycle sends the same unnormalized mass down every arc.
    # Using disjoint triples keeps the composed kernel easy to check without reversibility.
    order = list(states)
    rng.shuffle(order)
    kernel = {x: {x: F(1)} for x in states}
    for j in range(0, len(order)-2, 3):
        group = order[j:j+3]
        if any(a[0] != b[0] and (a[1]^b[1]).bit_count() > 1
               for a, b in zip(group, group[1:]+group[:1])):
            continue
        flow = min(mass[x] for x in group)/2
        for a, b in zip(group, group[1:]+group[:1]):
            delta = flow/mass[a]
            kernel[a][a] -= delta
            kernel[a][b] = delta
    return kernel


def propagate(law, kernel):
    result = {x: F(0) for x in law}
    for x, p in law.items():
        for y, v in kernel[x].items():
            result[y] += p*v
    return result


def main():
    ratio = 144*F(455, 8)*(F(1, 2**96)+F(1, 100*1024))
    assert ratio < F(2, 25)
    d30 = .3*log(.6)+.7*log(1.4)
    d25 = .25*log(.5)+.75*log(1.5)
    assert d30 > .082 and d25-ratio > .05
    rng = Random(38512)
    n = 4
    states = list(product(range(2), range(1 << n), range(2)))
    checked = crossings = 0
    for _ in range(6):
        # x includes four heads, plus a hidden bit h summed in each comparison.
        mass = {}
        for y, x, h in states:
            base = F(1) if not y else F(16, 4**x.bit_count())
            mass[y, x, h] = base*F(1+rng.randrange(5), 2)
        start = {s: F(0) for s in states}
        for _, x, h in states:
            start[0, x, h] = mass[0, x, h]/(mass[0, x, 0]+mass[0, x, 1])/2**n
        alive = {s: p*int(s[0] == 0 and s[1].bit_count() >= 3) for s, p in start.items()}
        for _ in range(20):
            kernel = invariant_cycles(states, mass, rng)
            assert propagate(mass, kernel) == mass
            following = propagate(alive, kernel)
            assert all(v <= mass[s]/2**n for s, v in following.items())
            assert all(not p or not y or x.bit_count() >= 2 for (y, x, _), p in following.items())
            flow = sum(v for (y, _, _), v in following.items() if y)
            crossings += int(flow > 0)
            assert flow <= sum(w for (y, x, _), w in mass.items() if y and x.bit_count() >= 2)/2**n
            alive = {s: p*int(s[0] == 0 and s[1].bit_count() >= 3) for s, p in following.items()}
            checked += len(states)
    assert crossings > 0
    print(f"Physical log-correction per head <= {float(ratio):.12f}, "
          f"single-site exponent margin {d25-float(ratio):.9f}")
    print(f"{checked} exact killed-law coordinates, {crossings} positive nonreversible switch flows")


if __name__ == "__main__":
    main()
