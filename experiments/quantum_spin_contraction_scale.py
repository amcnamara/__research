"""Exact controls for the proposed quantum reductions in both directions."""

from fractions import Fraction
from itertools import product

from interior_selector_marginal import bridge, mul, private


def guard_controls(t, first, second, aux):
    """The guard has four truth-table rows and the final source clause."""
    rows = []
    for selector, neg_literal in product(range(2), repeat=2):
        forbidden = (selector, neg_literal, 1 - (selector & neg_literal))
        rows.append(int((t, 1 - first, aux) != forbidden))
    rows.append(int(bool(1 - aux or second)))
    return rows


def physical_block(forbidden):
    """Sum the private gate and reward bits of a block with open ternary ends."""
    tensor = {}
    for t, x, w in product(range(2), repeat=3):
        first, second = x ^ forbidden[0], w ^ forbidden[1]
        entry = [[0] * 3 for _ in range(3)]
        for aux, reward in product(range(2), repeat=2):
            controls = guard_controls(t, first, second, aux)
            controls.append(int(bool(t or 1 - reward)))
            mat = private(controls[0])
            for j, control in enumerate(controls[1:]):
                mat = mul(mul(mat, bridge(1, demand=int(j == 0))), private(control))
            for u, v in product(range(3), repeat=2):
                entry[u][v] += mat[u][v]
        tensor[t, x, w] = entry
    return tensor


def check_exposed_legs():
    reference = physical_block((0, 0))
    checks = 0
    for forbidden in product(range(2), repeat=2):
        tensor = physical_block(forbidden)
        for (t, x, w), entries in tensor.items():
            assert entries == reference[t, x ^ forbidden[0], w ^ forbidden[1]]
            checks += 9
    return checks


def pair_weight(forbidden_words, penalty):
    total = 0
    for x, w in product(range(2), repeat=2):
        mass = 1
        for a, b in forbidden_words:
            clause_mass = 0
            for aux in range(2):
                controls = guard_controls(1, x ^ a, w ^ b, aux)
                clause_mass += penalty ** controls.count(0)
            mass *= clause_mass
        total += mass
    return total


def check_scales():
    penalties = (Fraction(0), Fraction(1, 1000), Fraction(1, 200))
    words = list(product(range(2), repeat=2))
    controls = 0
    for penalty in penalties:
        u = (1 + penalty) ** 2 * (1 + 7 * penalty)
        for a in words:
            high = pair_weight([a] * 3, penalty)
            low = pair_weight([p for p in words if p != a], penalty)
            assert high >= 3 and 1 <= low <= u
            if not penalty:
                assert high == 3 and low == 1
            controls += 1
        for n in range(1, 5):
            summed = sum(penalty ** sum(t == 0 and y == 1 for t, y in zip(
                bits[:n], bits[n:])) for bits in product(range(2), repeat=2*n))
            assert summed / (4**n) == ((3 + penalty) / 4) ** n
    bridge_bound = Fraction(101, 100)
    worst_penalty = max(penalties)
    b = bridge_bound**2 * (1 + worst_penalty)**2
    u = (1 + worst_penalty)**2 * (1 + 7 * worst_penalty)
    assert 2 / b > Fraction(19, 10)
    assert 3 / (u * bridge_bound**96) > Fraction(109, 100)
    return controls


def check_reverse_path_encoding():
    for h in range(1, 7):
        for final_flip in (0, 1):
            positive = negative = 0
            for internal in product(range(2), repeat=2*h - 1):
                path = (0, *internal, final_flip)
                if sum(x*y for x, y in zip(path, path[1:])) % 2:
                    negative += 1
                else:
                    positive += 1
            assert Fraction(positive - negative, 2**h) == 1 - final_flip
            assert Fraction(positive + negative, 2**h) == 2**(h - 1)
            assert Fraction(positive, positive + negative) == (
                Fraction(1, 2) + Fraction(1 - final_flip, 2**h))
    return 12


if __name__ == "__main__":
    print("Open-leg group entries checked:", check_exposed_legs())
    print("Matched clause-pair comparisons:", check_scales())
    print("Hadamard path comparisons:", check_reverse_path_encoding())
