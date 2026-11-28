"""Integrate closed left colors on paths of actual opened XOR spacers."""

from fractions import Fraction as F
from functools import cache

from known_parent_xor_gas import COLORS, endpoint_sum
from passive_packet_perfect_sample import coin


COLOR_RATE = F(2, 5)


@cache
def left_law(control, probe):
    weights = [endpoint_sum(control, probe, x, None) for x in COLORS]
    return tuple(F(w, sum(weights)) for w in weights)


def open_probability(controls, laws, opened, length, demand):
    true = {j for j in opened if controls[j]}
    if len(true) == length:
        # The unique unit demand is inconsistent around the closed trit ring.
        return F(0)
    result = F(1, 3)**(len(opened)-len(true))
    for start in true:
        if (start-1) % length in true:
            continue
        values = list(laws[start])
        j, shift = start, 0
        while j in true:
            shift -= int(j == demand)
            j = (j+1) % length
            values = [weight*laws[j][(x+shift) % 3] for x, weight in enumerate(values)]
        result *= sum(values)
    return result


def contracted_trial(stage, phase, marks, rng):
    """Return a coin for the actual coefficient divided by the stronger color envelope."""
    s = sum(v < stage.base.n for v in marks)
    if 2*s > stage.base.n:
        return False
    tau, opened, blocks, parents, lefts = stage.local(phase, marks)
    h = stage.pins | stage.draw_reference(phase, parents, rng)
    selector_weight = stage.local_ratio(phase, tau, blocks, h, {}, ())
    if not coin(selector_weight/stage.base.penalty**s, rng):
        return False
    if not opened:
        return True
    needed = set(lefts)
    controls, laws = {}, {}
    for i in blocks:
        words = stage.block_words(i, stage.tables(i, tau, h, {}, ()), rng)
        for g, word in words.items():
            group = stage.parent_group(g, h)
            bits = group.controls(tau, word)
            for j, slot in stage.base.positions[g]:
                if j in needed:
                    controls[j] = bits[slot]
                    laws[j] = left_law(bits[slot], group.kind == "probe")
    probability = open_probability(controls, laws, opened, len(stage.base.letters), stage.base.demand_after)
    return coin(probability/COLOR_RATE**len(opened), rng)
