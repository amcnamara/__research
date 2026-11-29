"""Check the strong-path versus free-corner face on printed horizontal cell pairs."""

from fractions import Fraction as F
from itertools import product

from check_strong_connectors_on_grid_corridors import RewardStrip, STATES


def ground(sign, strong, free):
    # Bit order is NW, NE, SE, SW. Only the printed NW corner is switched.
    return (strong ^ sign) | (strong << 1) | (strong << 2) | (free << 3)


def integer_link(strip, i, j, denominator):
    """Scale a two-bond table by the square of the single-bond denominator."""
    result = []
    for row in strip.links[i, j]:
        scaled = [F(value)*denominator**2 for value in row]
        assert all(value.denominator == 1 for value in scaled)
        result.append([v.numerator for v in scaled])
    return result


def check_strip(size, left_index, signs, inner, connector):
    strip = RewardStrip(1, size, signs, inner, connector)
    left, right = left_index, left_index+1
    num, den = connector.numerator, connector.denominator
    join = integer_link(strip, left, right, den)
    before = integer_link(strip, left-1, left, den) if left else None
    after = integer_link(strip, right, right+1, den) if right < size-1 else None
    bonds = 2 + 2*int(before is not None) + 2*int(after is not None)
    for site in (left, right):
        ground_states = {ground(signs[site], strong, free) for strong, free in product(range(2), repeat=2)}
        assert {v for v in STATES if strip.unary[site][v] == inner**9} == ground_states
        assert max(strip.unary[site][v] for v in STATES if v not in ground_states) <= inner**6

    # Divide out factor 64² from each perturbation. Each cell contributes at most
    # one factor 65/64. The hidden bit has already been averaged or revealed.
    def residual(x, y, hidden):
        marks = int((x.bit_count() & 1) == hidden) + int(((y >> 3) & 1) == hidden)
        return 65**marks * 64**(2-marks)

    seen = tight = perturbations = 0
    for previous, following in product(STATES if before else (None,), STATES if after else (None,)):
        left_vote = (previous >> 1) & 1 if before else None
        free_left = 1-((previous >> 2) & 1) if before else 0
        if after:
            votes = (following & 1) ^ signs[right+1], 1-((following >> 3) & 1)
            agreeing = votes[0] == votes[1]
        else:
            votes, agreeing = (), False
        # A split vote (or no right neighbor) leaves S_R free to oppose the left vote.
        strong_right = votes[0] if agreeing else 1-left_vote if before else 0
        xs = [ground(signs[left], s, free_left) for s in range(2)]
        ys = [ground(signs[right], strong_right, 1-s) for s in range(2)]
        assert xs[0] ^ xs[1] == 7 and ys[0] ^ ys[1] == 8
        left_weights = [strip.unary[left][x] * (before[previous][x] if before else 1) for x in STATES]
        right_weights = [strip.unary[right][y] * (after[y][following] if after else 1) for y in STATES]
        weight = [[left_weights[x]*right_weights[y]*join[x][y] for y in STATES] for x in STATES]
        diag = [weight[xs[s]][ys[s]] for s in range(2)]
        off = [weight[xs[s]][ys[1-s]] for s in range(2)]
        assert all(a*den == b*num for a, b in zip(diag, off))
        assert min(diag) >= inner**18 * num**(bonds-2)*den**2
        tight += min(diag) == inner**18 * num**(bonds-2)*den**2
        total = sum(map(sum, weight))
        assert total <= (4*inner**9+12*inner**6)**2 * num**bonds
        denom = (4+F(12, inner**3))**2
        assert F(min(diag), total) >= 1/(denom*connector**2)
        for hidden_weights in ((1, 0), (0, 1), (2, 3)):
            def mixture(x, y):
                return sum(h*residual(x, y, z) for z, h in enumerate(hidden_weights))
            for s in range(2):
                a = diag[s]*mixture(xs[s], ys[s])
                b = off[s]*mixture(xs[s], ys[1-s])
                assert b*num*64 <= a*den*65
                assert a >= diag[s]*sum(hidden_weights)*64**2
            # The perturbed normalizer is bounded above by 65² times the original
            # normalizer times the hidden mass. This prices both cells' residuals.
            pert_lower = F(min(diag)*64**2, total*65**2)
            assert pert_lower >= 1/(denom*connector**2*F(65,64)**2)
            perturbations += 1
        seen += 1
    return seen, tight, perturbations


def main():
    for shape in ((4, 1), (3, 0), (3, 1), (2, 0)):
        totals = [0, 0, 0]
        size, left = shape
        for inner, connector in ((2, F(3, 2)), (3, F(3))):
            for signs in product(range(2), repeat=size):
                values = check_strip(size, left, signs, inner, connector)
                totals = [a+b for a, b in zip(totals, values)]
        cases, tight, perturbed = totals
        if size == 4:
            assert tight > 0
        print(f"{size} cells, pair {left}–{left+1}: {cases:,} signed separator settings, "
              f"{tight:,} attain the two-lost-bond bound, {perturbed:,} hidden-bit comparisons.")


if __name__ == "__main__":
    main()
