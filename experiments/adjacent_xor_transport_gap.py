"""Exact controls for near-optimal scalar transports on adjacent XOR stars."""

from fractions import Fraction as F
from itertools import permutations, product


BUDGET = F(1, 256)
S0_LO, S0_HI = F(7071067811865475244, 10**19), F(7071067811865475245, 10**19)
P_LO, P_HI = 1-S0_HI, 1-S0_LO


def constants():
    # s0 = 1/sqrt(2), c = 2*s0 - 1, p = 1 - s0.
    assert 2*S0_LO**2 < 1 < 2*S0_HI**2
    assert 2*S0_LO - 1 > F(2, 5)
    assert 2*S0_HI - 1 + BUDGET < F(1, 2)
    assert (F(1, 16))**2 == BUDGET
    assert (F(61, 512)-F(5, 2)*BUDGET)**2 >= 3*BUDGET
    assert F(61, 512) < 1-3*P_HI
    assert F(1, 16) + F(5, 2)*BUDGET == F(37, 512)
    assert P_LO-F(37, 512) > F(1, 5)
    assert F(7, 2)*BUDGET == F(7, 512) < F(1, 50)


def physical_losses():
    m, eta, ratio, k_min = 1 << 11, F(1, 1 << 30), F(1, 1 << 81), 1 << 14
    unit = F(1, 1 << 14)
    assert F(1, 2*m) == 4*unit and F(1, k_min) == unit
    assert 25 * eta/2 < (2*unit)**2
    # log(2) < 1 gives a rational upper bound on the transcript term.
    assert 25*m*ratio*(1+5*m/eta)/2 < (8*unit)**2
    assert (4+1+2+8)*unit < BUDGET/2 - F(1, 1024)
    assert ratio - 552*F(1, 1 << 95) > F(1, 1 << 82)
    # Squaring the residual 3*Delta/8 in the variable-block bound.
    assert F(9, 64) / (25 * F(3 * 3001, 2)) >= F(1, 10**6)


def grid_stability(width):
    """Check both orientations; any coupling below cutoff must pass these tests."""
    near = 0
    selected = set()
    size = width**2
    for i in range(width+1):
        for j in range(width+1):
            u, v = i, j  # counts of zeros in the independent inputs
            if u*v < (width-u)*(width-v):
                u, v = width-u, width-v
            a, b = u*v, (width-u)*(width-v)
            # Fractional-knapsack scalar optimum, measured in units of 1/size.
            best = size - a - b + max(0, 2*a-size)
            assert (best+size)**2 >= 2*size**2
            if (256*(best+size)-size)**2 > 2*(256*size)**2:
                continue
            near += 1
            selected.add((u, v))
            assert 4*a >= size
            # Certify the pointwise stability estimates at the smallest feasible cost.
            cost = F(best, size)
            slack_lo = cost-(2*S0_HI-1)
            assert slack_lo > 0
            radius = 5*slack_lo/2
            assert (S0_HI-radius)**2 <= F(a, size) <= (S0_LO+radius)**2
            for zeros in (u, v):
                p_one = 1-F(zeros, width)
                distance_hi = max(abs(p_one-P_LO), abs(p_one-P_HI))
                assert max(0, distance_hi-radius)**2 <= slack_lo
                assert p_one > F(1, 5)
            # For larger feasible g the OR bound grows at slope 1 and its cap at 7/2.
            assert cost - F(1, 2) + F(b, size) <= F(7, 2)*slack_lo
    return (width+1)**2, near, selected


def coupling_checks(width, selected):
    """Enumerate vertices of the fair-target allocation polytope for each input pair."""
    size = width**2
    count = 0
    for u, v in sorted(selected):
        cells = (u*v, u*(width-v), (width-u)*v, (width-u)*(width-v))
        allocations = set()
        for order in permutations(range(4)):
            zero = [0]*4
            remaining = size//2
            for i in order:
                zero[i] = min(cells[i], remaining)
                remaining -= zero[i]
            assert remaining == 0
            allocations.add(tuple(zero))
        best = size - cells[0] - cells[3] + max(0, 2*cells[0]-size, 2*cells[3]-size)
        observed = []
        for zero in allocations:
            cost = 0
            or_error = 0
            for i in range(4):
                a, b = divmod(i, 2)
                for z, mass in ((0, zero[i]), (1, cells[i]-zero[i])):
                    cost += mass*int(a != z) + mass*int(b != z)
                    or_error += mass*int((a | b) != z)
            assert or_error == cost - size//2 + cells[3] - 2*zero[3]
            observed.append(cost)
        assert min(observed) == best
        count += len(allocations)
    return count


def gauge_checks():
    """Check all atomic costs under both center flips and the induced bridge flip."""
    atoms = witness_atoms = 0
    for a, e, bridge, b, d, z, w, i, j in product(range(2), repeat=9):
        costs = (int(a != z)+int(b != z), int(e != w)+int(d != w),
                 int(bridge != z^w)+int((b^d) != (z^w)))
        left, right, middle = a^i, e^j, bridge^i^j
        x, y, first, last = b^i, d^j, z^i, w^j
        assert costs == (int(left != first)+int(x != first),
                         int(right != last)+int(y != last),
                         int(middle != first^last)+int((x^y) != (first^last)))
        if x != y and (left if x == 0 else right):
            assert (left | x) == (right | y) == (middle | (x^y)) == 1
            failures = (first != (left | x), last != (right | y),
                        (first^last) != (middle | (x^y)))
            assert any(failures)
            witness_atoms += 1
        atoms += 1
    return atoms, witness_atoms


def dependent_pair_checks(width):
    """Enumerate correlated B-pair tables; A may have arbitrary internal dependence."""
    valid = witness = 0
    for both in range(width+1):
        for left in range(width-both+1):
            for right in range(width-both-left+1):
                x, y = left+both, right+both
                parity = left+right
                for flipped in (False, True):
                    probs = (F(x, width), F(y, width),
                             F(width-parity if flipped else parity, width))
                    # Lower distances give a superset of pooled-stability candidates.
                    distances = [max(F(0), P_LO-p, p-P_HI) for p in probs]
                    if max(distances) > F(37, 512) or sum(distances) > F(61, 512):
                        continue
                    assert not flipped
                    valid += 1
                    assert 10*max(left, right) > width
                    for a in range(width//5+1, int(width*(P_HI+F(37, 512)))+1):
                        # Whichever endpoint is zero, its A is independent of the B pair.
                        mass = F(max(left, right)*a, width**2)
                        assert mass > F(1, 50) > F(7, 2)*BUDGET
                        witness += 1
    return valid, witness


def adjacent_parities(word, m):
    return (word ^ (word >> 1)) & ((1 << (m-1)) - 1)


def cost_accounting(m):
    """Compare the decoded scalar costs to attainable edits after modal reduction."""
    words = range(1 << m)
    count = 0
    for a, b, z in product(words, repeat=3):
        private_errors = (b^z).bit_count()
        center_cost = (a^z).bit_count()
        parity = adjacent_parities(z, m)
        leaf_parity_errors = (adjacent_parities(b, m)^parity).bit_count()
        for bridge in range(1 << (m-1)):
            bridge_cost = (bridge^parity).bit_count()
            decoded = center_cost + private_errors + bridge_cost + leaf_parity_errors
            assert decoded <= center_cost + 3*private_errors + bridge_cost
            count += 1
    matching = list(range(0, m-1, 2))
    used = [site for i in matching for site in (i, i+1)]
    assert len(set(used)) == 2*len(matching) == 2*(m//2)
    return count


def main():
    constants()
    physical_losses()
    width = 256
    grid, near, selected = grid_stability(width)
    selected.update(product(range(0, width+1, 16), repeat=2))
    couplings = coupling_checks(width, selected)
    atoms, contradictions = gauge_checks()
    tables, witnesses = dependent_pair_checks(64)
    costs = sum(cost_accounting(m) for m in range(1, 5))
    print(f"{grid:,} scalar marginal pairs, {near:,} near-optimal pairs, "
          f"{couplings:,} fair-target allocation vertices.")
    print(f"{atoms:,} gauge-transformed atoms including {contradictions:,} OR contradictions; "
          f"{tables:,} dependent pair tables and {witnesses:,} independent endpoint witnesses.")
    print(f"{costs:,} printed-to-decoded cost inequalities on segments of one to four stars.")
    print("Certified pooled slack 1/256, leading gain 1/512, and the physical exponent 2^-82.")


if __name__ == "__main__":
    main()
