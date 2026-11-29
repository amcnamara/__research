"""Sample the two endpoint marginals independently and check their full moment bounds."""

from itertools import product
from fractions import Fraction
from random import Random, SystemRandom

from repeated_connectors_on_the_physical_grid import calibrated_bounds


def draw_separated_pairs(model, rng=None):
    """Return a full proposal draw on a one-cell-high row of length divisible by three."""
    if model.cell_shape != (1, model.cells) or not model.cells or model.cells % 3:
        raise ValueError("the proposal requires a row of 3m cells")
    if rng is None:
        rng = SystemRandom()
    first_word = model.draw_word(rng)
    pins = {i: (first_word >> (4*i)) & 15 for i in range(0, model.cells, 3)}
    for left in range(1, model.cells, 3):
        right = left + 1
        left_word = model.draw_word(rng, pins)
        right_word = model.draw_word(rng, pins)
        pins[left] = (left_word >> (4*left)) & 15
        pins[right] = (right_word >> (4*right)) & 15
    return model.sample_exact(rng, pins)


def check_four_atom_bound():
    """Use the characteristic polynomial to compare singular values exactly."""
    tested = 0
    for a, b, c, d in product(range(1, 9), repeat=4):
        if a*d <= b*c:
            continue
        floor = min(a, b, c, d)
        ratio = Fraction(a*d, b*c)
        # The extremal face [[1,1],[1,r]] has smallest eigenvalue psi(r).
        # Enclose that root by rational bisection, then check the scaled original.
        low, high = Fraction(0), Fraction(1)
        for _ in range(24):
            mid = (low+high)/2
            if (1-mid)*(ratio-mid) >= 1:
                low = mid
            else:
                high = mid
        threshold = (floor*low)**2
        trace = a*a+b*b+c*c+d*d
        assert 2*threshold <= trace
        assert threshold**2-trace*threshold+(a*d-b*c)**2 >= 0
        tested += 1
    # For r=5/2 the minimizing face has singular values 3 and 1/2.
    # Append a row along its leading vector (1,2); all the slack mass is off-face.
    for extra in range(1, 33):
        rows = [(2, 2), (2, 5), (extra, 2*extra)]
        aa = sum(a*a for a, b in rows)
        ab = sum(a*b for a, b in rows)
        bb = sum(b*b for a, b in rows)
        assert (aa-1)*(bb-1) == ab*ab and aa+bb > 2
    return tested, 32


def check_signed_prefixes():
    """Price the marginal product after explicitly summing a remote perturbation."""
    from check_strong_connectors_on_grid_corridors import RewardStrip, STATES

    cases = 0
    for reward in (Fraction(17, 16), Fraction(5, 4)):
        tilt = 1+(reward-1)/3
        for mask in range(4):
            strip = RewardStrip(1, 6, [(mask >> (i % 2)) & 1 for i in range(6)], 2, reward)
            left, right = 2+mask, 9-mask
            base = [[strip.unary[1][x]*strip.unary[2][y]*strip.links[0, 1][left][x]
                     *strip.links[1, 2][x][y]*strip.links[2, 3][y][right]
                     for y in STATES] for x in STATES]
            x0, y0 = next((x, y) for x, y in product(STATES, repeat=2)
                          if strip.unary[1][x] == max(strip.unary[1])
                          and strip.unary[2][y] == max(strip.unary[2])
                          and strip.links[1, 2][x][y] == reward**2)
            hidden = {(i, j): strip.unary[4][i]*strip.unary[5][j]
                      *strip.links[3, 4][right][i]*strip.links[4, 5][i][j]
                      for i, j in product(STATES, repeat=2)}
            for prefix in ((), (6,), (6, 8)):
                bins = [sum(w for word, w in hidden.items() if word[:len(prefix)] == prefix
                            and (word[0] ^ word[1]) % 2 == parity) for parity in (0, 1)]
                table = [[weight*(tilt*bins[(x ^ y) % 2]+bins[1-(x ^ y) % 2])
                          for y, weight in enumerate(row)] for x, row in enumerate(base)]
                total = sum(map(sum, table))
                rows = list(map(sum, table))
                cols = list(map(sum, zip(*table)))
                face = [table[x0][y0], table[x0][y0 ^ 15],
                        table[x0 ^ 15][y0], table[x0 ^ 15][y0 ^ 15]]
                assert face[0]*face[3] >= reward**4/tilt**2*face[1]*face[2]
                assert min(face)*256*reward**6*tilt**2 >= total
                diameter = reward**4*tilt**2
                for row in table:
                    ratios = [w/c for w, c in zip(row, cols)]
                    assert max(ratios) <= diameter*min(ratios)
                moment = sum(table[x][y]**2/(rows[x]*cols[y]) for x, y in product(STATES, repeat=2))
                assert 1 < moment <= (1+diameter)**2/(4*diameter)
                cases += 1
    return cases, cases*256


def check_sampler_access():
    """Audit each prefix and exact completion using a labelled call transcript."""
    class RecordedRow:
        def __init__(self, cells):
            self.cells = cells
            self.cell_shape = 1, cells
            self.calls = []

        def draw_word(self, rng, pins=None):
            record = dict(pins or {})
            word = sum((record[i] if i in record else rng.randrange(16)) << (4*i)
                       for i in range(self.cells))
            self.calls.append((record, word))
            return word

        def sample_exact(self, rng, pins):
            self.calls.append((dict(pins), None))
            return tuple(pins[i] for i in range(self.cells))

    count = 0
    for seed, cells in product(range(8), (3, 6, 9, 12)):
        row = RecordedRow(cells)
        out = draw_separated_pairs(row, Random(seed))
        assert len(row.calls) == 2*cells//3+2
        assert row.calls[0][0] == {}
        known = {i: row.calls[0][1] >> (4*i) & 15 for i in range(0, cells, 3)}
        for i in range(cells//3):
            left, right = 3*i+1, 3*i+2
            (pins_a, word_a), (pins_b, word_b) = row.calls[2*i+1:2*i+3]
            assert pins_a == pins_b == known
            known[left] = word_a >> (4*left) & 15
            known[right] = word_b >> (4*right) & 15
        assert row.calls[-1] == (known, None) and dict(enumerate(out)) == known
        count += 1
    return count


if __name__ == "__main__":
    g, h, u, _ = calibrated_bounds()
    lower_gain = g*(1-Fraction(1, 2**209))
    first = u//(2*lower_gain)+1
    assert first == 36438880179317305245696000000001
    assert (first-1)*2*lower_gain <= u < first*2*lower_gain and first < h
    print("first certified repetitions, quadratic comparison threshold", first, u//lower_gain+1)
    print("positive-odds faces, exact sharpness extensions", *check_four_atom_bound())
    print("summed signed pair tables, atoms", *check_signed_prefixes())
    print("complete endpoint-sampler transcripts", check_sampler_access())
