"""Exact integer state-vector checks for alternating native clause phases and mixers."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random


def rotate(value, quarter_turns):
    """Multiply a Gaussian integer by i^quarter_turns."""
    x, y = value
    return ((x, y), (-y, x), (-x, -y), (y, -x))[quarter_turns % 4]


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def norm(z):
    return z[0] ** 2 + z[1] ** 2


def block_index(word, scope, signs):
    return sum((((word >> v) ^ (signs >> p)) & 1) << p for p, v in enumerate(scope))


def round_state(state, blocks, tables, mixer_turns):
    # Diagonal multipliers are i^table. Each mixer is exp(-/+ i*pi*X/4)
    # up to a common sqrt(2) factor, or the identity when its entry is zero.
    new = [rotate(z, sum(tab[block_index(w, scope, s)]
                         for (scope, s), tab in zip(blocks, tables)))
           for w, z in enumerate(state)]
    for v, turns in enumerate(mixer_turns):
        if not turns:
            continue
        for w in range(len(new)):
            if w & (1 << v):
                continue
            t = w ^ (1 << v)
            low, high = new[w], new[t]
            new[w] = add(low, rotate(high, turns))
            new[t] = add(high, rotate(low, turns))
    return new


def bit_bias(state, site):
    mass = sum(map(norm, state))
    return Fraction(sum((-1 if w & (1 << site) else 1) * norm(z)
                        for w, z in enumerate(state)), mass)


def check_balancing():
    # Two blocks on left 0 have private pairs within its star; another left
    # uses right sites from both pairs, so those phases must cancel on trace.
    scopes = ((0, 2, 3), (0, 4, 5), (1, 2, 4))
    rng = Random(314159)
    checks = balanced = 0
    for _ in range(8):
        tab = [rng.randrange(4) for _ in range(8)]
        other = [rng.randrange(4) for _ in range(8)]
        for t, s in product(range(2), repeat=2):
            # Each phi below uses the same h on both signed left-0 blocks.
            # With our diagonal i^h, rho01 has the opposite orientation to
            # the note's h, so compute directly from h(+) minus h(-).
            phi = (0, 0)
            for right in range(4):
                phi = add(phi, rotate((1, 0), tab[2 * right] - tab[2 * right + 1]))
            factors = [phi if polarity == 0 else (phi[0], -phi[1]) for polarity in (t, s)]
            ph_im = factors[0][0] * factors[1][1] + factors[0][1] * factors[1][0]
            blocks = [(scopes[0], t | 6), (scopes[1], s | 2), (scopes[2], 5)]
            for twist in (-1, 1):
                final = round_state([(1, 0)] * 64, blocks, [tab, tab, other],
                                    [twist, -twist, 1, -1, 1, 0])
                # Mixing matrix I+i^twist X has Z bias twist*2 Im(rho01).
                assert bit_bias(final, 0) == Fraction(twist * ph_im, 16)
                if t != s:
                    assert bit_bias(final, 0) == 0
                    balanced += 1
                checks += 1
    return checks, balanced


def check_parity():
    scopes = ((0, 2, 3), (0, 4, 5), (1, 5, 6))
    rng = Random(271828)
    number, nonuniform = 0, 0
    for signs in product((0, 1), repeat=3):
        blocks = list(zip(scopes, signs))
        state = [(1, 0)] * 128
        for _ in range(4):
            tables = []
            for _ in blocks:
                a, b = rng.randrange(4), rng.randrange(4)
                tables.append([a if i.bit_count() % 2 == 0 else b for i in range(8)])
            state = round_state(state, blocks, tables, [rng.choice((-1, 0, 1)) for _ in range(7)])
            for left in (0, 1):
                assert bit_bias(state, left) == 0
                number += 1
            nonuniform += len(set(map(norm, state))) > 1
    assert nonuniform > 0
    return number, nonuniform


def planted_counts(scopes):
    n = max(max(vs) for vs in scopes) + 1
    # a=1/8. Planted negative literal bits at weight one each have 3/16.
    opts = [(0, 2), (1, 3), (2, 3), (4, 3), (7, 5)]
    counts = Counter()
    for word in range(1 << n):
        masks = [block_index(word, scope, 0) for scope in scopes]
        for outcome in product(opts, repeat=len(scopes)):
            key, weight = 0, 1
            for e, ((local, p), mask) in enumerate(zip(outcome, masks)):
                key |= (local ^ mask) << (3 * e)
                weight *= p
            counts[key] += weight
    return counts


def check_planted():
    forest = ((0, 2, 3), (0, 4, 5), (1, 5, 6))
    counts = planted_counts(forest)
    assert len(counts) == 8 ** len(forest) and len(set(counts.values())) == 1
    cycle = ((0, 1, 2), (0, 1, 3))
    cycle_law = planted_counts(cycle)
    cycle_mask = 3 | (3 << 3)
    numerator = sum(((-1) ** ((key & cycle_mask).bit_count())) * p for key, p in cycle_law.items())
    assert Fraction(numerator, sum(cycle_law.values())) == Fraction(1, 16)
    return len(counts), len(cycle_law)


def check_raw_rounds():
    # Compute 64 complete two-block signed state laws at each depth. Exact
    # octant phases produce nonuniform probabilities after the X mixers.
    scopes = ((0, 1, 2), (0, 3, 4))
    counts = planted_counts(scopes)
    direct = [0] * 3
    planted = [0] * 3
    direct_best = [0] * 3
    planted_best = [0] * 3
    denom = [0] * 3
    for key, multiplicity in counts.items():
        blocks = [(scope, key >> (3 * i) & 7) for i, scope in enumerate(scopes)]
        state = [(1, 0)] * 32
        costs = [sum(block_index(w, scope, s).bit_count() == 2 for scope, s in blocks)
                 for w in range(32)]
        for p in range(3):
            tab = [(p + 1) * int(j.bit_count() == 2) for j in range(8)]
            state = round_state(state, blocks, [tab, tab], [(-1, 1, -1)[p]] * 5)
            masses = list(map(norm, state))
            value = sum(cost * mass for cost, mass in zip(costs, masses))
            optimized = sum(min(costs[w], costs[w ^ 1]) * mass for w, mass in enumerate(masses))
            direct[p] += value
            direct_best[p] += optimized
            planted[p] += multiplicity * value
            planted_best[p] += multiplicity * optimized
            denom[p] += 6 * sum(masses)
    for p in range(3):
        assert planted[p] * 64 == direct[p] * sum(counts.values())
        assert planted_best[p] * 64 == direct_best[p] * sum(counts.values())
        assert direct_best[p] <= direct[p]
    return 3 * len(counts), [Fraction(v, n) for v, n in zip(direct, denom)]


if __name__ == "__main__":
    tested, balanced = check_balancing()
    fair, nonuniform = check_parity()
    forest, cycle = check_planted()
    rounds, raw = check_raw_rounds()
    print(f"{tested} full raw single-site marginals ({balanced} balanced), {fair} parity marginals")
    print(f"{nonuniform} nonuniform multi-round parity output laws; {forest} forest and {cycle} cyclic sign atoms")
    print(f"{rounds} exact multi-round raw circuits with direct and best-left readout; "
          f"uniform-sign direct mean by depth {', '.join(map(str, raw))}")
