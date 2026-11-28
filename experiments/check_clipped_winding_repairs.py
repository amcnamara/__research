"""Exact native clipping laws, tilted pressures and adaptive edit-radius checks."""

from fractions import Fraction as F
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_directed_walls_on_the_cold_torus import atoms, exact_excess
from check_toroidal_cold_clause_partition import grid_shape, torus_clauses
from clipped_winding_repairs_on_the_cold_torus import ClippedWindingProposal, STRAIGHT, axis_distance
from correlated_bond_information import log_bounds
from directed_walls_on_the_cold_torus import GROUND, lift_columns
from optimal_source_words_from_regular_leaf_pairs import fwht
from straight_walls_on_the_cold_torus import column_defects
from toroidal_cold_clause_partition import COLD, TorusClauseLoss


def pressure_bounds():
    t, c = COLD, F(3, 4)
    v = [F(1) if x in (0, 15) else F(13, 40) for x in range(16)]
    ratios = []
    for x in range(16):
        terms = []
        for y in range(16):
            k = (x ^ y).bit_count()
            vertical = (column_defects(x, 0).bit_count()+column_defects(y, 0).bit_count())//2
            power = vertical+k-2*(k % 2)
            assert power >= 0
            terms.append(t**power*c**(2*(k % 2))*v[y])
        ratios.append(sum(terms)/v[x])
    assert max(ratios) < F(433, 250)
    assert F(277, 160)+F(640, 13)*t < F(433, 250)
    assert all(sum((x ^ y).bit_count() == 1 for y in GROUND) == 2 for x in GROUND)
    base = (1+2*c)**2/((1+t)**8*F(433, 250))
    for b, exponent in ((F(1, 280), F(1, 64)), (F(1, 288), F(1, 32)), (13*t, F(7, 4))):
        assert log_bounds(base)[0] >= (512*b+exponent)*log_bounds(2)[1]

    # Independent total-loss test with the original unmarked partition functions.
    u, b = 2**109, F(1, 2**153)
    rho, s = t*u, t*u*u
    assert s <= F(1, 32) and rho == F(1, 2**147) and s**4 == rho/32
    for x in range(16):
        weights = [1 if y in (0, 15) else 3*s**3 for y in range(16)]
        paid = sum(s**(column_defects(x, 0).bit_count()+(x ^ y).bit_count())*weights[y]
                   for y in range(16))
        assert paid <= (1+16*s**4)*weights[x]
    assert 4*rho-4*rho**2-8*t-16*s**4-2*b*log_bounds(u)[1] > rho


def tilted_trace(strip, tilt):
    """Independent positive-integer transfer for the odd horizontal join statistic."""
    rows = [[q*tilt**((x ^ y).bit_count() % 2) for y, q in enumerate(row)]
            for x, row in enumerate(strip.matrix)]
    total = 0
    for root in strip.starts:
        counts = [int(y == root) for y in range(16)]
        for _ in range(strip.width):
            counts = [sum(row[y]*counts[y] for y in range(16)) for row in rows]
        total += counts[root]
    return total


def convolution(a, b):
    n = len(a)
    converted = fwht([u*v for u, v in zip(fwht(a), fwht(b))])
    assert all(x % n == 0 for x in converted)
    return [x//n for x in converted]


def width_words(w):
    costs, _, _ = atoms(w)
    cuts = []
    cols = []
    for i, (_, d) in enumerate(costs):
        word = tuple(((i << 1) >> (4*j)) & 15 for j in range(w))
        mask = sum(((x ^ y).bit_count() % 2) << j
                   for j, (x, y) in enumerate(zip(word, (*word[1:], word[0]))))
        assert mask.bit_count() <= d-w
        cols.append(word)
        cuts.append(mask)
    return costs, cols, cuts


def finite_law(data, w, t, rng):
    costs, cols, cuts = data
    radius = int((1+13*t)*w)
    clip = ClippedWindingProposal(w, t, radius)
    n = len(costs)
    p, q = t.as_integer_ratio()
    powers = [p**k*q**(8*w-k) for k in range(8*w+1)]
    x = [powers[d] for _, d in costs]
    y = [powers[d] for d, _ in costs]
    target, source = sum(x), sum(y)
    ball = [int(d <= radius) for _, d in costs]
    straight = [sum(h << (4*j) for j in range(w)) >> 1 for h in STRAIGHT]
    allowed = [i for i, yes in enumerate(ball) if yes]
    inside_y, inside_x = convolution(y, ball), convolution(x, ball)
    emitted = [4*px*inside_y[i]+sum(y[i ^ k]*(target-inside_x[i ^ k]) for k in straight)
               for i, px in enumerate(x)]
    total = 4*source*target
    assert sum(emitted) == total and all(v > 0 for v in emitted)
    for i in (0, n-1, *(rng.randrange(n) for _ in range(4))):
        assert inside_y[i] == sum(y[i ^ k] for k in allowed)
        assert clip.score(cols[i]) == F(emitted[i], total)
    if w == 3 and t == F(1, 16):
        pushed = [0]*n
        for j, prior in enumerate(y):
            taken = 0
            for k in allowed:
                i = j ^ k
                pushed[i] += 4*prior*x[i]
                taken += x[i]
            for k in straight:
                pushed[j ^ k] += prior*(target-taken)
        assert pushed == emitted

    u = int(F(3, 4)/t)
    target_tilt = sum(px*u**mask.bit_count() for px, mask in zip(x, cuts))
    source_tilt = sum(py*u**(2*mask.bit_count()) for py, mask in zip(y, cuts))
    assert target_tilt == tilted_trace(clip.target, u)
    assert source_tilt == tilted_trace(clip.source, u*u)
    witness = F(target_tilt**2*source, target**2*source_tilt*u**(2*(radius-w)))
    excess, classes = exact_excess(x, emitted)
    moment = 1+excess
    assert moment >= witness
    tv = F(sum(abs(4*source*px-v) for px, v in zip(x, emitted)), 2*total)
    if t == COLD:
        assert abs(tv/t**2-(6 if w == 3 else 12)) < F(1, 10**8)
        if w == 3:
            assert abs(moment-9) < F(1, 10**8)
        else:
            assert abs(moment/(1 << 513)-1) < F(1, 10**8)
    else:
        expected = (22494, 219189506) if w == 3 else (67956, 1823005180)
        assert (int(tv*10**8), int(moment*10**8)) == expected
    return len(allowed), classes, float(witness), excess.denominator.bit_length()


def native(w, rng):
    grid = grid_shape(4, w)
    seam = {e for e, cross in enumerate(grid.crossings) if cross & 2}
    clauses = torus_clauses(grid, True, seam)
    model = TorusClauseLoss(clauses, grid)
    outcomes = set()
    for t, radius in ((F(1, 4), w+2), (COLD, w)):
        clip = ClippedWindingProposal(w, t, radius)
        for _ in range(24):
            source, cut, accepted = clip.draw_pair(rng)
            d = axis_distance(source, cut)
            assert w <= d <= radius
            if t == F(1, 4):
                outcomes.add((accepted, d))
            word = lift_columns(model, cut, rng)
            assert set(word) == set(model.names)
            assert direct_loss(clauses, word) == 8*w+axis_distance((0,)*w, cut)
        word = clip.draw_word(model, rng)
        assert set(word) == set(model.names)
    assert (False, w) in outcomes and (True, w+2) in outcomes
    return 50


def main():
    pressure_bounds()
    rng = Random(7001)
    print('16 tilted parity rows, 16 total-loss rows and all three native budget exponents.')
    for w in (3, 4):
        data = width_words(w)
        for t in (F(1, 16), COLD):
            allowed, classes, witness, bits = finite_law(data, w, t, rng)
            print(f'w={w}, t=2^-{t.denominator.bit_length()-1}, {len(data[0])} native atoms,'
                  f' {allowed} allowed edits, {classes} atom classes,'
                  f' finite tilted witness {witness:.8g}, exact excess denominator {bits} bits.',
                  flush=True)
        print(f'{native(w, rng)} full native words at width {w}.')


if __name__ == '__main__':
    main()
