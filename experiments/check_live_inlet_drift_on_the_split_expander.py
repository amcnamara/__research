"""Score live inlet bits and two coupled drifts on the actual split and padded clauses."""

from random import Random

from check_passive_split_core_surplus import CoreCounts
from check_quiet_clone_flips import canonical


def audit(counts, word):
    model = counts.model
    s, r = counts.counts(word)
    inlets = (word & counts.inlets).bit_count()
    w = 4*s - 5*r
    empty = arcs = pins = marked = ds = dr = di = 0
    for j, ((support, corner), row) in enumerate(counts.work):
        if word & support != corner:
            continue
        if j >= 8*counts.k:
            receiver = counts.owner[row[1]]
            arcs += 1
            empty += not (word & counts.masks[receiver])
        elif j % 8 < 2:
            pins += 1
    for (support, corner), row in counts.rows:
        if word & support != corner:
            continue
        for v in row:
            after = word ^ (1 << (abs(v)-1))
            ones, occupied = counts.counts(after)
            ds += ones-s
            dr += occupied-r
            di += (after & counts.inlets).bit_count()-inlets
            marked += 1
    dw = 4*ds-5*dr
    assert len(model.printed) == 112*counts.k and ds == arcs-pins
    assert ds <= s and di + inlets >= 2*empty
    assert dw + 4*w >= s-empty >= inlets
    g = 2*w + inlets
    dg = 2*dw + di
    assert dg+4*g >= 2*s and dw+6*w >= g
    # Five times D and thirty-five times E avoid rational accumulated drift.
    d, e = 5*g-2*s, 35*w-2*s
    assert 5*dg-2*ds+4*d >= 0
    assert 35*dw-2*ds+6*e >= 7*d
    return s, r, inlets, empty, dw, ds, marked


def main():
    rng = Random(439193)
    states = choices = tight = 0
    for k in (4, 8, 15, 24):
        counts = CoreCounts(k)
        model = counts.model
        initial = sum(b << j for j, b in enumerate(canonical(model, k)))
        for word in [initial, 0, *((1 << model.sites)-1 ^ (1 << j) for j in range(8)),
                     *(rng.getrandbits(model.sites) for _ in range(80))]:
            choices += audit(counts, word)[-1]
            states += 1
        for v in range(1, k//4+1):
            word = counts.outlets(3*v, v)
            for pads in (0, rng.getrandbits(model.sites-model.clones) << model.clones):
                s, r, h, empty, dw, ds, marked = audit(counts, word | pads)
                assert (s, r, h, empty, dw, ds) == (5*v, 4*v, 0, 5*v, 0, 5*v)
                assert 35*dw-2*ds < 0
                tight += 1
                choices += marked
    return states, choices, tight


if __name__ == "__main__":
    print("Native drift words, literal choices and attaining outlet arrays", main())
