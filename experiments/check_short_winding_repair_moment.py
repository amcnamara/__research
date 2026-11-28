"""Verify the strict 1.27-width budgets and the rare-record mass calculation."""

from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_exact_winding_transport import native_model
from check_periodic_winding_repair_profiles import CYCLE
from clipped_winding_repairs_on_the_cold_torus import axis_distance
from exact_transport_of_four_row_winding_records import columns, packed
from near_double_width_winding_transport import COLD, STRAIGHT, excess
from replica_exchange_on_four_row_winding_records import pinned
from short_winding_repair_with_full_moment import (
    ShortWindingProposal, cyclic_interval, interval_parent, parent_for_moment,
)


def parent_tests():
    rng = Random(897)
    checks = 0
    for w in (3, 4, 64, 93, 128, 257, 1024):
        words = ([columns(i, w) for i in range(0, 1 << (4*w), 2)] if w <= 4 else
                 [pinned(tuple(rng.randrange(16) for _ in range(w))) for _ in range(120)])
        for speed, hold in product((1, 2, 3, 4), (1, 2, 3, 4, 8)):
            words.append(pinned(tuple(CYCLE[(speed*(j//hold)) % 8] for j in range(w))))
        for word in words:
            score = excess(word, 1)
            if 200*score <= 27*w:
                continue
            y = parent_for_moment(word)
            assert 100*axis_distance(y, word) <= 127*w
            assert 25*(2*score-excess(y, 0)+300) >= w
            checks += 1
    b = F(27, 100)
    assert 4*F(3, 2)*b > (F(3, 2)-b+F(21, 500))**2
    assert 21*(1+F(3, 2)/(b/2))+8 < 300
    assert F(21, 500)*200000-300 >= F(200000, 25)
    assert (1+COLD)**400 < 2
    return checks


def exact_three():
    # Count both actual branches by literal pairs before testing the transfer score.
    w = 3
    words = [columns(k, w) for k in range(0, 1 << (4*w), 2)]
    energy = [[excess(z, s) for z in words] for s in range(2)]
    weights = [[1 << (256*(20-e)) for e in row] for row in energy]
    zs, zt = map(sum, weights)
    allowed = [j for j, z in enumerate(words) if axis_distance((0,)*w, z) <= 127*w//100]
    menu = [(g, cyclic_interval(w, start, length)) for g in STRAIGHT
            for start in range(w) for length in range(w+1)]
    space = len(words)*len(menu)
    output = [0]*len(words)
    for i, source in enumerate(weights[0]):
        accepted = 0
        for h in allowed:
            j = i^h
            atom = weights[1][j]
            output[j] += space*((1 << w)-1)*source*atom
            accepted += atom
        output[i] += space*source*(zt+((1 << w)-1)*(zt-accepted))
    for j, x in enumerate(words):
        for g, interval in menu:
            i = packed(interval_parent(x, g, interval))//2
            if i ^ j in allowed:
                amount = weights[0][i]*zt
                output[j] += amount
                output[i] -= amount
    denominator = (1 << w)*space*zs*zt
    assert sum(output) == denominator and min(output) > 0
    for j, x in enumerate(words):
        if 200*energy[1][j] > 27*w:
            i = packed(parent_for_moment(x))//2
            assert output[j] >= weights[0][i]*zt
        else:
            low = sum(z for z, e in zip(weights[0], energy[0]) if 200*e <= 27*w)
            assert output[j] >= space*((1 << w)-1)*low*weights[1][j]
    proposal = ShortWindingProposal(w)
    selected = [0, 1, 3, 7, 14, 15, 117, 397, 710, 1024, 1811, 2047]
    for j in selected:
        assert proposal.score(words[j]) == F(output[j], denominator)
    return len(words), len(words)*len(allowed), space, len(selected)


def native():
    rng = Random(55142)
    count = 0
    for width in (4, 8, 16):
        proposal = ShortWindingProposal(width)
        clauses, model = native_model(width)
        for _ in range(20):
            y, x, full = proposal.draw_native(model, rng)
            assert 100*axis_distance(y, x) <= 127*width
            assert direct_loss(clauses, full) == 9*width+excess(x, 1)
            count += 1
    return count


if __name__ == "__main__":
    print("strict radius and excess checks", parent_tests())
    print("atoms, eligible independent pairs, interval choices and exact scores", exact_three())
    print("complete native proposals", native())
