"""Check the joint old zero set on recoded received matrices and words."""

from itertools import product
from random import Random

from old_zero_sets_from_full_block_images_of_demand_evaluations import (
    Layer, basis, dot, joint_zeros, recover, span, units)
from calibrating_independent_signs_in_two_ordered_demand_quotients import (
    recover as signed_reader, scale)
from recovering_rotations_of_a_truncated_quotient_from_ordered_checks import (
    ONES, PAD, inner, lift, local, sections)


def singleton():
    common = []
    for q in (3, 5):
        B = inner(q)
        W = (local(B)+list(sections(q, B[1:3], ONES, 2))
             + list(sections(q, B[3:], ONES, 3))[:5])
        H = basis(q, W+[PAD], 25)
        signs = (1,)*11+(-1,)+(1,)*13
        assert H == tuple(scale(q, h, signs) for h in H)
        word = PAD if q == 3 else (0,)*25
        flipped = scale(q, word, signs)
        assert flipped == (lift(q, [PAD, local(B)[2]], (3, -2)) if q == 3 else word)
        assert len(basis(q, W, 25)) == len(H)+1
        common.append((int(q == 3), 0))
        try:
            recover(q, H, 5, 5, 1, 2, 2, (0, 1, 3, 4))
        except ValueError as ex:
            assert "single block" in str(ex)
        else:
            raise AssertionError("failed to reject singleton")
    assert [all(x == 0 for x in pair) for pair in zip(*common)] == [False, True]
    print("same kernels, same given pair, old zero on middle block changes")


def swap(q, swapped):
    d = 9
    B = inner(q)
    a = Layer(q, d, B[1:3], 6)
    b = Layer(q, d, B[3:], 4)
    r = Random(100*q+583)
    coins = Random(583)
    signs = tuple(coins.choice((1, -1)) for _ in range(45))
    private = [(0,)*(5*i)+B[0]+(0,)*(5*(d-i-1)) for i in range(d)]
    W = (private+a.generate([a.vector(1)]*d)
         + b.generate([b.vector(r.randrange(1, q*q)) for _ in range(d)])[:7])
    old = (0,)*35+(1,)*10

    def recode(w):
        v = list(scale(q, w, signs))
        if swapped:
            v[0], v[3] = v[3], v[0]
        return tuple(v)

    H = basis(q, map(recode, W+[old]), 45)
    try:
        signed_reader(q, H, B[:1], B[1:3], B[3:], d, 6, range(7), 1)
        assert not swapped
        reason = "success"
    except ValueError as ex:
        assert swapped
        reason = str(ex)
    out = recover(q, H, d, 5, 1, 2, 6, range(7))
    assert out.map_dimensions == (20, 25)
    assert out.image_dimensions == (21, 28)
    assert out.new == span(q, map(recode, W), 45)
    print(q, "swap", swapped, "earlier:", reason, "new image", len(out.new))
    return out, [recode(lift(q, W+[old], [1]*28+[v])) for v in range(q)]


def encoder(q, blocks, m, linear):
    # Signed permutations are common to both primes. General basis changes
    # are independent and also include a shear in every block.
    rng = Random(407+q*int(linear))
    permutations = [rng.sample(range(m), m) for _ in range(blocks)]
    signs = [rng.choice((-1, 1)) for _ in range(m*blocks)]

    def recode(row):
        out = []
        for i, p in enumerate(permutations):
            v = [signs[m*i+j]*row[m*i+j] % q for j in p]
            if linear:
                for j in range(1, m):
                    v[j] = (v[j]+v[j-1]) % q
            out.extend(v)
        return tuple(out)

    return recode


def triangle(q, linear):
    m, blocks = 8, 19
    n = m*blocks
    rng = Random(2049+q)
    a = Layer(q, blocks, units(m)[1:4], 7)
    b = Layer(q, blocks, units(m)[4:], 4)
    W = ([units(n)[i*m] for i in range(blocks)]
         + a.generate([a.vector(1)]*blocks)
         + b.generate([b.vector(rng.randrange(1, q**4)) for _ in range(blocks)])[:13])
    off = range(11, 19) if q == 3 else range(3, 11)
    old = [(1, 0, -1)+(0,)*16, (0, 1, -1)+(0,)*16,
           (0,)*3+tuple(int(i not in off) for i in range(3, blocks))]
    rep = [tuple(x for x in w for _ in range(m)) for w in old]
    recode = encoder(q, blocks, m, linear)
    H = list(basis(q, map(recode, W+rep), n))
    rng.shuffle(H)
    out = recover(q, H, blocks, m, 1, 3, 7, off)
    assert out.new == span(q, map(recode, W), n)
    assert out.image_dimensions == (40, 32)
    assert len(out.new) == 53 and len(out.old) == 3
    projected = [out.project(recode(w)) for w in rep]
    scales = []
    for x, y in zip(zip(*old), zip(*projected)):
        if any(x):
            f, = (z for z in range(1, q) if all((z*u-v) % q == 0 for u, v in zip(x, y)))
            scales.append(f)
        else:
            assert not any(y)
            scales.append(0)
    words = []
    for z in product(range(q), repeat=3):
        nuisance = [rng.randrange(q) for _ in W]
        if z == (1, 1, 1):
            nuisance = [0]*len(W)
        given = recode(lift(q, W+rep, nuisance+list(z)))
        desired = lift(q, old, z)
        assert all(dot(h, given) % q == 0 for h in H)
        assert out.project(given) == scale(q, desired, scales)
        words.append((given, desired))
    print("prime", q, "shears", linear, "dimensions", out.map_dimensions,
          out.image_dimensions, "word count", len(words))
    return out, words


def pairs(linear):
    left, a = triangle(3, linear)
    right, b = triangle(5, linear)
    maps = {3: left, 5: right}
    covered = different = 0
    for (u, x), (v, y) in product(a, b):
        answer = joint_zeros(maps, {3: u, 5: v})
        want = tuple(i for i in range(19) if not x[i] and not y[i])
        assert answer == want
        covered += int(not answer)
        different += (bool(answer) != any(not i and not j for i, j in zip(u, v)))
    # The all-one coefficient tuple leaves no physical common zero in
    # the shared signed permutation test with the new contribution off.
    if not linear:
        assert all(x or y for x, y in zip(a[13][0], b[31][0]))
    # Choose nonzero first and second values with nonzero sum. Both
    # individual padding scalars must also be nonzero.
    assert covered == 14*13*2*4 and different
    print("old covers", covered, "of", len(a)*len(b), "physical disagreement", different)


if __name__ == "__main__":
    singleton()
    for changed in (False, True):
        left, a = swap(3, changed)
        right, b = swap(5, changed)
        for i, j in product(range(3), range(5)):
            got = joint_zeros({3: left, 5: right}, {3: a[i], 5: b[j]})
            assert got == tuple(range(7 if i or j else 9))
    for flag in (False, True):
        pairs(flag)
