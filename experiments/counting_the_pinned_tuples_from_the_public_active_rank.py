"""Count labelled menu tuples on the pinned cyclic one-pool family only.

Promise the translated injective image in 1f0c0bf3d, including a fixed final
pin. This does not test membership, and does not count arbitrary gate lifts.
"""
from collections import Counter
from functools import reduce
from itertools import product
from math import factorial
from operator import xor
from random import Random

from two_families_of_odd_demands_on_the_same_slots import offered
from weights_on_both_sides_of_a_public_whitney_flip import align, expected, public


def linear(vectors, target=0):
    span = {}
    for v in vectors:
        while v:
            b = v.bit_length()
            if b not in span:
                span[b] = v
                break
            v ^= span[b]
    while target and target.bit_length() in span:
        target ^= span[target.bit_length()]
    return len(span), not target


def count_pinned(menus, target):
    # Nothing below assumes knowledge of the cycles, extra label or pin.
    status, _, _ = public.select(menus, target, flow=False)
    if status == "outside":
        raise ValueError("common pool reader declined")
    if status == "empty":
        return 0
    _, active, pool = align([dict.fromkeys(m) for m in menus])
    rank, _ = linear(set.union(*active))
    t, extra = divmod(rank+2, 4)
    s = len(menus)-2*t+1
    assert t >= 3 and extra in (0, 1) and s >= 3 and len(pool) in (s, s+1)
    return t*(8 >> extra)*factorial(s)


def enumerate_masks(real, y):
    # Enumerate all subsets, including those that do not cover a special
    # group. A selected rectangle has an origin and two binary switches.
    frames = []
    for slot in real:
        a, b, c, d = sorted(slot)
        assert a ^ b ^ c == d
        frames.append((a, a ^ b, a ^ c))
    out = Counter()
    for mask in range(1 << len(real)):
        residual = y
        v = []
        for j, (a, b, c) in enumerate(frames):
            if mask >> j & 1:
                residual ^= a
                v.extend((b, c))
        rank, ok = linear(v, residual)
        if ok:
            out[mask.bit_count()] += 1 << (len(v)-rank)
    return dict(out)


def check():
    rng = Random(808)
    small = large = tested = 0
    for (t, s), extra, neutral, pin in product(
            ((3, 3), (3, 4), (4, 5), (6, 7), (13, 12), (22, 9)), range(2), range(2), range(2)):
        source, d, step = offered(t, extra, s, neutral)
        width = max(set().union(*source)).bit_length()
        # Inject by a triangular map plus an additional dense component.
        columns = [(1 << j) | rng.getrandbits(j) | (rng.getrandbits(width) << width)
                   for j in range(width)]

        def inject(w):
            return reduce(xor, (u for j, u in enumerate(columns) if w >> j & 1), 0)

        shifts = [rng.getrandbits(2*width+7) for _ in source]
        menus = [{inject(u) ^ z for u in U} for U, z in zip(source, shifts)]
        rng.shuffle(menus)
        y = reduce(xor, shifts, inject(d ^ (pin*step)))
        assert count_pinned(menus, y) == pin*t*(8 >> extra)*factorial(s)
        if t <= 4:
            # Here the source is used for the independent oracle only.
            active = [{inject(u) for u in U[-4:]} for U in source]
            goal = inject((d ^ (pin*step)) & ((1 << (4*t-1+extra))-1))
            assert enumerate_masks(active, goal) == expected(t, s, extra, pin)
            small += 1
            tested += 1 << len(menus)
        else:
            large += 1
    print("all weights", small, "supports", tested, "larger", large)


if __name__ == '__main__':
    check()
