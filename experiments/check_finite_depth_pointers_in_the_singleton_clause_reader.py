"""Run the pointer comparison with exact amplitudes and truncated Walsh registers."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations


SCALE = 505
DEN = 2 * SCALE
AXES = ((505, 0), (495, 100), (303, 404), (0, 505))
assert all(z*z + x*x == SCALE*SCALE for z, x in AXES)


def marker(party, question, shared):
    return 1 << (question * 3 + (0 if shared or question % 3 == 0 else party))


def apply_spin(state, party, question, scheme):
    z, x = AXES[(question + (party if scheme else 0)) % len(AXES)]
    result = defaultdict(int)
    for (mask, spin, pointers), a in state.items():
        if z:
            result[mask, spin, pointers] += a * (-z if spin & (1 << party) else z)
        if x:
            result[mask, spin ^ (1 << party), pointers] += a * x
    return {k: v for k, v in result.items() if v}


def shift(state, direction, depth, completion_sign):
    result = defaultdict(int)
    for (mask, spin, pointers), a in state.items():
        new = mask ^ direction
        if new.bit_count() <= depth:
            result[new, spin, pointers] += a
        else:
            result[mask, spin, pointers] += completion_sign * a
    return {k: v for k, v in result.items() if v}


def observable(state, party, question, depth, scheme, shared):
    acted = apply_spin(state, party, question, scheme)
    sign = (-1)**(party + question)
    return shift(acted, marker(party, question, shared), depth, sign)


def write(state, party, question, pointer, depth, scheme, shared):
    # The two projectors (I +/- O)/2 write the +/- flags via XOR.
    result = defaultdict(int)
    for (mask, spin, flags), a in state.items():
        result[mask, spin, flags] += SCALE * a
        result[mask, spin, flags ^ pointer] += SCALE * a
    for (mask, spin, flags), a in observable(state, party, question, depth, scheme, shared).items():
        result[mask, spin, flags] += a
        result[mask, spin, flags ^ pointer] -= a
    return {k: v for k, v in result.items() if v}


def agreement(state, question, depth, scheme, shared):
    # Extend the *joint* Walsh shift as an involution at the boundary.
    # Scale the resulting (I + O_B O_C)/2 to the denominator of two writes.
    result = defaultdict(int)
    for key, a in state.items():
        result[key] += 2 * SCALE**2 * a
    moved = apply_spin(apply_spin(state, 1, question, scheme), 2, question, scheme)
    direction = marker(1, question, shared) ^ marker(2, question, shared)
    for key, a in shift(moved, direction, depth, 1).items():
        result[key] += 2 * a
    return {k: v for k, v in result.items() if v}


def mass(state, steps, flag=0):
    total = sum(a*a for (_, _, flags), a in state.items() if not flag or flags & flag)
    return Fraction(total, 2 * DEN**(2*steps))


def mismatch(state, steps, site, first, second, flag, depth, scheme, shared):
    state = write(state, first, site, flag, depth, scheme, shared)
    state = write(state, second, site, flag, depth, scheme, shared)
    return mass(state, steps + 2, flag)


def reader_controls():
    init = {(0, 0, 0): 1, (0, 7, 0): 1}
    prefixes = joint_blocks = changed_probabilities = small_costs = 0
    for shared in (True, False):
        for scheme in (0, 1):
            for sites in permutations(range(4), 3):
                prefix, last = sites[:-1], sites[-1]
                depth = 2*len(prefix) + 2
                solo = mirrored = projected = init
                cost = Fraction(0)
                for i, site in enumerate(prefix):
                    solo = write(solo, 2, site, 1 << i, depth, scheme, shared)
                    mirrored = write(mirrored, 2, site, 1 << i, depth, scheme, shared)
                    mirrored = write(mirrored, 1, site, 1 << i, depth, scheme, shared)
                    projected = agreement(projected, site, depth, scheme, shared)
                    assert {k: v for k, v in mirrored.items() if k[2] == 0} == projected
                    cost += mismatch(init, 0, site, 1, 2, 1, depth, scheme, shared)
                    joint_blocks += 1
                steps = 2 * len(prefix)
                assert mass(mirrored, steps) == mass(solo, len(prefix)) == 1
                overlap = Fraction(sum(mirrored.get(k, 0)*a for k, a in init.items()),
                                   2 * DEN**steps)
                distance_squared = 2 - 2*overlap
                assert 0 <= distance_squared <= 4*cost
                small_costs += 0 < 4*cost < 1
                flag = 1 << len(prefix)
                final = mismatch(solo, len(prefix), last, 0, 2, flag, depth, scheme, shared)
                paired = mismatch(mirrored, steps, last, 0, 2, flag, depth, scheme, shared)
                initial = mismatch(init, 0, last, 0, 2, flag, depth, scheme, shared)
                assert final == paired
                # Test final <= (sqrt(initial) + 2 sqrt(cost))^2 without roots.
                slack = final - initial - 4*cost
                assert slack <= 0 or slack**2 <= 16 * initial * cost
                changed_probabilities += final != initial
                prefixes += 1
    assert changed_probabilities and small_costs
    return prefixes, joint_blocks, changed_probabilities, small_costs


def boundary_controls():
    # For this question the two individual shifts are distinct.
    # The product of their completed observables need not be an involution.
    depth, q, scheme, shared = 3, 1, 0, False
    bad = 0
    for mask in range(256):
        if mask.bit_count() > depth:
            continue
        state = {(mask, 3, 0): 1}
        projected = agreement(state, q, depth, scheme, shared)
        assert agreement(projected, q, depth, scheme, shared) == {
            k: DEN**2 * a for k, a in projected.items()
        }
        data = state
        for party in (2, 1, 2, 1):
            data = observable(data, party, q, depth, scheme, shared)
        bad += data != {(mask, 3, 0): SCALE**4}
    assert bad
    return sum(m.bit_count() <= depth for m in range(256)), bad


if __name__ == "__main__":
    print("Prefixes, zero blocks, changed final probabilities and small nonzero costs", reader_controls())
    print("Boundary projections checked and failures of the naive squared observable", boundary_controls())
