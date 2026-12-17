"""Two tests of the chosen-cut baseline on the reduced r1871 signed print.

The receiver gets just the public clauses and arity. Its random choices are
enumerated. The separate checker has the genuine words and generator data.
These fixed readers are controls. Neither works on every signing.
"""
from fractions import Fraction as F
from random import Random

from adding_a_local_correction_to_a_public_parity import Cut
from checking_eight_equal_gains_on_the_signed_public_diagonal import (
    H,
    X,
    calibrated,
    chord,
    circuit,
    high,
    packed,
    parity,
    quotient,
    read,
    relabel,
    rename,
    satisfied,
)

# Probe BOTH polarities at the same physical site. The checker below
# verifies that this one test layout puts an old site here.
SITE = 734324


def receiver(n, clauses):
    model = read(n, clauses, power=4)
    cells, images = quotient(model, 256)
    assert len(cells) == len(images) == 8
    assert all(x.bit_count() == 1 for x in cells)
    assert SITE <= n and 1 << (SITE-1) not in cells
    return model.loops, cells, images, calibrated(cells, images, 2)


def local(packed_mask, slot, flip):
    # This table x AND (hidden XOR flip) acts on the indicated loop and site.
    return Cut(packed_mask, (slot, SITE-1), 1 << (1+2*(1-flip)))


def response(mask, slot, flip, hidden, image):
    return parity(mask & image) ^ ((image >> slot & 1) & (hidden ^ flip))


def check(lo, cells, images, law, a, b):
    change = packed(a ^ b, lo)
    assert change in images and all(im.bit_count() == 4 for im in images)
    u = a >> (SITE-1) & 1
    assert u == b >> (SITE-1) & 1
    slots = [x.bit_length()-1 for x in cells]
    assert tuple(slots) == tuple(j-1 for j in lo)

    def physical(mask, slot, flip):
        linear = sum(x for i, x in enumerate(cells) if mask >> i & 1)
        cut = local(linear, slots[slot], flip)
        assert cut(a) ^ cut(b) == response(mask, slot, flip, u, change)

    # The first distribution starts from the calibrated cut and adds
    # a uniform loop to its parity. Include all the overflow tapes.
    total = 1 << law.width
    weights = [256*(v-w)+total-law.cdf[-1] for v, w in zip(law.cdf, [0]+law.cdf)]
    assert sum(weights) == 256*total
    mu = F(10134233, 16777216)
    for mask in range(256):
        for i in range(8):
            for flip in (0, 1):
                physical(mask ^ (1 << i), i, flip)
    for im in images:
        for h in (0, 1):
            for flip in (0, 1):
                score = F(sum(w*response(mask ^ (1 << i), i, flip, h, im)
                              for i in range(8) for mask, w in enumerate(weights)),
                          8*sum(weights))
                assert score == (mu if h ^ flip else F(1, 2))
    print("shared correction", u, change, "pure", F(1, 2), "corrected", mu,
          "or", F(1, 2), flush=True)

    # Second distribution. Target a uniform image and choose a uniform
    # parity. At that image prescribe separation iff h matches a target bit.
    # The two seeds of the *rule* are complementary. No choosing after scoring.
    for mode in (0, 1):
        wins = [[0]*8 for _ in (0, 1)]
        for j, target in enumerate(images):
            i = (target & -target).bit_length()-1
            for mask in range(256):
                flip = 1 ^ (j & 1) ^ mode ^ parity(mask & target)
                physical(mask, i, flip)
                for h in (0, 1):
                    for t, im in enumerate(images):
                        wins[h][t] += response(mask, i, flip, h, im)
        p = [[F(v, 8*256) for v in row] for row in wins]
        # Every image by itself can demand the favorable value of the site.
        assert all(sorted(col) == [F(7, 16), F(9, 16)] for col in zip(*p))
        # Dual bound for any common mixture: uniform over the eight images.
        assert all(sum(row)/8 == F(1, 2) for row in p)
        # Matching primal: uniform over the two possible site values.
        assert all(sum(col)/2 == F(1, 2) for col in zip(*p))
        print("joint hidden choice", mode, "actual", p[u][images.index(change)],
              "substitute", sum(p[u])/8, flush=True)
        yield p[u][images.index(change)]


def test():
    seed = next(i for i in range(400, 500) if (drawing := circuit(i)) is not None)
    printer, actual = drawing
    n, rows = printer.full()
    columns, clauses = rename(n, rows, Random(847))
    del rows
    print("signed", seed, n, len(clauses), flush=True)
    lo, cells, images, law = receiver(n, clauses)
    # The rest is verification only. The 8 roots and 4 suffixes have
    # nonzero endpoints with distinct hits, as checked by circuit.
    a, b = (relabel(v, columns) for v in printer.pair(actual))
    assert satisfied(clauses, a, b)
    assert columns[36] == -SITE  # first old bit
    raw = [chord(high(H, x)) for x in X]
    assert set(images) == {sum(1 << lo.index(abs(columns[printer.tags[i, i]]))
                               for i in range(8) if c >> i & 1) for c in raw}
    assert sorted(check(lo, cells, images, law, a, b)) == [F(7, 16), F(9, 16)]


if __name__ == "__main__":
    test()
