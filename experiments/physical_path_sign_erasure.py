"""Exact controls for the gas root sampler and the capped signed-path mixture."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def subsets(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask
    yield 0


def gas_control():
    # Repeated local overlaps plus one branch, including signed tilted marks.
    adjacency = (6, 13, 11, 22, 8)
    full = (1 << len(adjacency)) - 1
    r = F(1, 97)
    comparisons = 0

    def components(mask):
        while mask:
            component = mask & -mask
            last = 0
            while last != component:
                last = component
                for i in bits(last):
                    component |= adjacency[i] & mask
            yield component
            mask ^= component

    def closed(component):
        result = component
        for i in bits(component):
            result |= adjacency[i]
        return result

    def canonical_code(root, occupied):
        seen = {root}
        word = []

        def visit(site):
            for port, target in enumerate(bits(adjacency[site])):
                if occupied >> target & 1 and target not in seen:
                    seen.add(target)
                    word.append(port)
                    visit(target)
                    word.append(bits(adjacency[target]).index(site))

        visit(root)
        assert len(seen) == occupied.bit_count()
        return tuple(word)

    def allowed(component):
        return (component & 0b01011).bit_count() <= 2

    for signs in (0, 3, 17, 30, 31):
        def raw(component, seed):
            parity = (component & signs).bit_count() % 2
            return r ** component.bit_count() * F(1 + 2 * (seed ^ parity), 4)

        def activity(component):
            return F(1, 3) * raw(component, 0) + F(2, 3) * raw(component, 1)

        @cache
        def weight(occupied):
            pieces = list(components(occupied))
            if not all(map(allowed, pieces)):
                return F(0)
            return prod(map(activity, pieces), start=F(1))

        @cache
        def root_law(host, root):
            masses = {0: F(1)}
            codes = set()
            for component in subsets(host):
                if not component >> root & 1 or not allowed(component):
                    continue
                if list(components(component)) != [component]:
                    continue
                code = canonical_code(root, component)
                assert len(code) == 2 * (component.bit_count() - 1) and code not in codes
                codes.add(code)
                residual = host ^ (1 << root)
                vacant = F(1)
                for site in bits(closed(component) & residual):
                    vacant *= root_law(residual, site)[0]
                    residual ^= 1 << site
                for seed, prior in ((0, F(1, 3)), (1, F(2, 3))):
                    # Trial code mass and local thinning. The common trial
                    # normalizer cancels after the retry.
                    envelope = r ** component.bit_count()
                    masses[component, seed] = envelope * prior * (raw(component, seed) / envelope) * vacant
            total = sum(masses.values())
            return {choice: mass / total for choice, mass in masses.items()}

        for host in subsets(full):
            for root in bits(host):
                direct = defaultdict(F)
                partition = F(0)
                for occupied in subsets(host):
                    mass = weight(occupied)
                    if not mass:
                        continue
                    partition += mass
                    chosen = next((c for c in components(occupied) if root in bits(c)), 0)
                    if not chosen:
                        direct[0] += mass
                        continue
                    for seed, prior in ((0, F(1, 3)), (1, F(2, 3))):
                        direct[chosen, seed] += mass * prior * raw(chosen, seed) / activity(chosen)
                assert root_law(host, root) == {key: val / partition for key, val in direct.items()}
                comparisons += len(direct)
    return comparisons


def path_control():
    gates = 0
    for penalty in (F(1, 3), F(1, 9), F(1, 64)):
        p = 2 * penalty / (1 + penalty) ** 2
        for left, right, sign, selector in product(range(2), repeat=4):
            trailing = right ^ sign
            total = F(0)
            for first, second in product(range(2), repeat=2):
                failures = 0
                for front, tail, gate in ((1-left, trailing, first), (left, 1-trailing, second)):
                    failures += gate != (selector & (1-front))
                    failures += bool(gate and not tail)
                total += penalty ** failures
            base = (1 + penalty) * (1 + penalty**2)
            if selector:
                normalizer = (1 + penalty) ** 3
                assert total / normalizer == p + (1 - 2*p) * (left ^ right == sign)
            else:
                assert total == base
            gates += 1
    return gates


def cap_control():
    n, k, p = 5, 2, F(1, 4)
    full = (1 << n) - 1
    first = (1 << k) - 1
    epsilon = 2 * p
    guesses = list(subsets(first))

    def differences(spins):
        return (spins ^ (spins >> 1)) & full

    def target(spins, signs):
        errors = (differences(spins) ^ signs).bit_count()
        return F(1, 2) * p**errors * (1-p)**(n-errors)

    cost = []
    over = sum(epsilon**f.bit_count() * (1-epsilon)**(n-f.bit_count())
               for f in subsets(full) if f.bit_count() < k)
    comparisons = 0
    for signs in subsets(full):
        moment = F(0)
        good_total = proposal_total = rare_mass = F(0)
        for spins in range(1 << (n+1)):
            pi = target(spins, signs)
            good = F(0)
            uncut = F(0)
            for flags in subsets(full):
                if (differences(spins) ^ signs) & ~flags:
                    continue
                count = flags.bit_count()
                mass = epsilon**count * (1-epsilon)**(n-count) / 2**(1+count)
                uncut += mass
                if count >= k:
                    good += mass
            guess = sum(target(spins, (signs & ~first) | g) for g in guesses) / len(guesses)
            proposal = (good + over * (spins == 0) + guess) / 2
            assert pi == uncut and proposal >= pi / 2**(k+1)
            good_total += good
            proposal_total += proposal
            rare_mass += pi * (good < pi/2)
            moment += pi**2 / proposal
            comparisons += 1
        assert good_total + over == proposal_total == 1
        assert rare_mass <= 2 * over and moment <= 4 + 2**(k+2) * over
        cost.append(moment)
    return comparisons, over, max(cost)


def tree_control():
    for degree in range(2, 21):
        r = F(1, 10**5 * degree**4)
        theta = r / (1-degree**2*r)
        bound = 1+20*r
        ratio = 3 * bound**(degree+1)
        heavy = bound * r * ratio / (1-degree**2*r*ratio)
        assert degree**2*r*ratio < F(1, 2) and (1+heavy)/(1+theta) <= bound


if __name__ == "__main__":
    print("Root and mark probabilities verified:", gas_control())
    print("Literal sign and chart cases verified:", path_control())
    total, overflow, moment = cap_control()
    print("Capped path atom comparisons:", total)
    print("Overflow mass:", overflow, "maximum reverse moment:", float(moment))
    tree_control()
    print("Exponential forest bounds checked for degrees 2 through 20")
