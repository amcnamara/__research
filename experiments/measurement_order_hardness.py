"""Exact controls for balanced measurements whose order can encode any word."""

from fractions import Fraction as Q
from itertools import product
from math import prod

import contextual_plane_relaxation as guarded


SIZE = 8
UNIT = tuple(int(i == j) for i, j in product(range(SIZE), repeat=2))
HUB = tuple(int(i % 4 == j % 4 and i // 4 != j // 4)
            for i, j in product(range(SIZE), repeat=2))


def scale(c, a):
    return tuple(c * x for x in a)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def multiply(a, b):
    return tuple(sum(a[i*SIZE+k] * b[k*SIZE+j] for k in range(SIZE)
                     if a[i*SIZE+k] and b[k*SIZE+j])
                 for i, j in product(range(SIZE), repeat=2))


def trace(a):
    return sum(a[i*(SIZE+1)] for i in range(SIZE))


def lift(b):
    return tuple((1-2*(i//4)) * b[4*(i % 4) + j % 4] if i//4 == j//4 else 0
                 for i, j in product(range(SIZE), repeat=2))


def guarded_palette():
    palette = set()
    for _, _, _, projectors in guarded.square_contexts():
        atoms = [p for p in projectors if guarded.trace(p)]
        assert len(atoms) == 4
        for signs in product((-1, 1), repeat=4):
            b = tuple(Q(sum(s*x for s, x in zip(signs, column)), 8) for column in zip(*atoms))
            palette.add(lift(b))
    assert len(palette) == 68
    for f in palette:
        assert trace(f) == 0 and multiply(f, f) == UNIT and scale(-1, f) in palette
        assert multiply(HUB, f) == scale(-1, multiply(f, HUB))
    return sorted(palette)


def arc(f, t):
    return add(scale((1-t*t)/(1+t*t), f), scale(2*t/(1+t*t), HUB))


def observe(state, f, sign):
    if sign is None:
        return scale(Q(1, 2), add(state, multiply(f, multiply(state, f))))
    p = scale(Q(1, 2), add(UNIT, scale(sign, f)))
    return multiply(p, multiply(state, p))


def check_transition(f, length):
    steps = 0
    for k in range(length):
        t, s = Q(k, length), Q(k+1, length)
        a, b = arc(f, t), arc(f, s)
        assert multiply(a, a) == multiply(b, b) == UNIT
        error = (t-s)**2 / ((1+t*t)*(1+s*s))
        assert (1-Q(trace(multiply(a, b)), SIZE))/2 == error <= Q(1, length**2)
        for first, second in product((-1, 1), repeat=2):
            p = scale(Q(1, 2), add(UNIT, scale(first, a)))
            q = scale(Q(1, 2), add(UNIT, scale(second, b)))
            transition = (1-error) if first == second else error
            assert multiply(p, multiply(q, p)) == scale(transition, p)
            steps += 1
    return steps


def check_resets(palette):
    states = [UNIT]
    for f in palette:
        children = []
        for state in states:
            after_hub = observe(state, HUB, None)
            for sign in (-1, 1):
                child = observe(after_hub, f, sign)
                assert trace(child) == Q(trace(state), 2)
                assert observe(child, f, sign) == child
                assert observe(child, scale(-1, f), -sign) == child
                children.append(child)
        states = children
    return len(states)


def check_encoded_words(f):
    # Three labeled sites all have the same physical observable. Placing them in
    # opposite signed groups changes their relative classical outputs.
    length = 8
    descending = [Q(k, length) for k in reversed(range(length))]
    ascending = [Q(k, length) for k in range(1, length+1)]
    no_switch = prod(1-(s-t)**2/((1+s*s)*(1+t*t))
                     for t, s in zip([Q(1), *descending], descending))**4
    assert no_switch >= 1-Q(4, length)
    checked = 0
    for w in product((-1, 1), repeat=3):
        good_mass = Q(0)
        for orientation in (-1, 1):
            state = observe(UNIT, HUB, None)
            for sign in (-1, 1):
                place = scale(sign, f)
                for t in descending:
                    state = observe(state, arc(place, t), None)
                for wi in w:
                    if wi == sign:
                        state = observe(state, f, wi*orientation)
                for t in ascending:
                    state = observe(state, arc(place, t), None)
            good_mass += Q(trace(state), SIZE)
        assert no_switch <= good_mass <= 1
        checked += 1
    return checked


if __name__ == "__main__":
    palette = guarded_palette()
    samples = [palette[k] for k in (2, 14, 27, 42, 59)]
    steps = sum(check_transition(f, length) for f in samples for length in (2, 5))
    print(f"{len(palette)} guarded signed types and {steps} rational projector transitions passed")
    print(f"{check_resets(samples)} exact joint sign patterns after hub resets passed")
    print(f"{check_encoded_words(samples[0])} different words encoded by orders passed")
