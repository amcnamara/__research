"""Exact rational controls for finite-temperature selectors and block parity masking."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def power2(j):
    return Fraction(1 << j) if j >= 0 else Fraction(1, 1 << (-j))


def failed(row, x):
    bits = [((x >> (abs(lit) - 1)) & 1) ^ (lit < 0) for lit in row]
    return bits[0] == bits[1] == bits[2]


def flags(rows, x):
    return sum(int(failed(c, x)) << i for i, c in enumerate(rows))


def reward_table(n, b, j):
    """Count every actual reward vector, then integrate it at fixed selectors."""
    table = []
    for s in range(1 << n):
        inactive_rewards = sum(((1 << b) - 1) << (b * i) for i in range(n) if not (s >> i) & 1)
        histogram = [0] * (n * b + 1)
        for rewards in range(1 << (n * b)):
            histogram[(rewards & inactive_rewards).bit_count()] += 1
        active = s.bit_count()
        passive_bits = (n - active) * b
        for t in range(n * b + 1):
            assert histogram[t] == (comb(passive_bits, t) << (active * b) if t <= passive_bits else 0)
        integrated = sum(count * power2(-j * t) for t, count in enumerate(histogram))
        assert integrated == 2**(b * active) * (1 + power2(-j))**passive_bits
        table.append(integrated)
    return table


def selector_control():
    # A is the old-clause cost; L penalizes each disagreement of neighboring
    # selectors. A reward bit b contributes J*(1-s)*b to the energy.
    n, a, ell, b, j = 4, 18, 24, 3, 3
    all_on = (1 << n) - 1
    all_rows = [(1, 2, 3), (1, 2, -3), (1, -2, 3), (1, -2, -3)]
    sources = {"YES": all_rows[:3] + [all_rows[2]], "NO": all_rows}
    graphs = {
        "cycle": [(0, 1), (1, 2), (2, 3), (3, 0)],
        "complete": list(combinations(range(n), 2)),
    }
    rewards = reward_table(n, b, j)
    factor = (2 / (1 + power2(-j)))**b
    assert factor == Fraction(4096, 729)
    cases = 0
    for name, edges in graphs.items():
        min_expansion = min(
            Fraction(sum(((s >> i) ^ (s >> h)) & 1 for i, h in edges),
                     min(s.bit_count(), n - s.bit_count()))
            for s in range(1, all_on)
        )
        assert ell * min_expansion > max(a, j * b)
        for label, rows in sources.items():
            energies = [flags(rows, x) for x in range(8)]
            assert min(f.bit_count() for f in energies) == (0 if label == "YES" else 1)
            # All-zero selectors and rewards give energy zero for every old x.
            assert all((f & 0).bit_count() == 0 for f in energies)
            mass = [Fraction()] * (all_on + 1)
            original_partition = Fraction()
            ground_states = 0
            for s in range(all_on + 1):
                boundary = sum(((s >> i) ^ (s >> h)) & 1 for i, h in edges)
                on = s.bit_count()
                # Resolve a tie toward phase zero.
                ref = all_on if on > n / 2 else 0
                changed = s ^ ref
                size = changed.bit_count()
                for f in energies:
                    active_fails = (s & f).bit_count()
                    bare = ell * boundary + a * active_fails
                    weight = power2(-bare) * rewards[s]
                    reduced = power2(-bare) * factor**on
                    assert weight == rewards[0] * reduced
                    original_partition += weight
                    mass[s] += reduced
                    if bare == 0:
                        ground_states += 1 << (b * on)
                    if not size:
                        continue
                    # Test all possible numbers of occupied reward bits at
                    # changed sites, hence every unintegrated energy difference.
                    for ones in range(b * size + 1):
                        reward_difference = j * ones * (1 if ref == all_on else -1)
                        gain = bare - a * (ref & f).bit_count() + reward_difference
                        assert gain >= ell * boundary - max(a, b * j) * size > 0
                        cases += 1
                    majority_weight = power2(-a * (ref & f).bit_count()) * factor**ref.bit_count()
                    assert reduced / majority_weight <= power2(-ell * boundary) * max(factor, power2(a) / factor)**size
                    assert reduced < majority_weight
            z = sum(mass)
            assert original_partition == rewards[0] * z
            assert ground_states == 8 + sum(f == 0 for f in energies) * 2**(b * n)
            means = [sum(weight for s, weight in enumerate(mass) if s & (1 << i)) / z for i in range(n)]
            if label == "YES":
                assert min(means) > Fraction(99, 100)
            else:
                assert max(means) < Fraction(1, 100)
            print(f"{name} {label}: four activation probabilities in [{float(min(means)):.8f}, "
                  f"{float(max(means)):.8f}], exact ground count {ground_states}")
    print(f"{cases} fixed-reward majority energy comparisons; exact integrated activity ratio {factor}")


def walsh(values):
    result = list(values)
    width = 1
    while width < len(result):
        for start in range(0, len(result), 2 * width):
            for j in range(start, start + width):
                a, b = result[j], result[j + width]
                result[j], result[j + width] = a + b, a - b
        width *= 2
    return result


def masked_two_body():
    # Each strictly positive old law has only one-site and two-site energies.
    # Its two parity-masked copies have opposite block biases under a field flip.
    blocks = 3
    for k in (2, 3, 4):
        full = (1 << k) - 1
        masks = [full << (k * i) for i in range(blocks)]
        max_panels = [sum(mask ^ (1 << (i * k + j)) for i, (mask, j) in enumerate(zip(masks, missing)))
                      for missing in product(range(k), repeat=blocks)]
        biases = []
        for lock in (0, 1):
            old = []
            for word in range(1 << blocks):
                a, b, c = [(word >> i) & 1 for i in range(3)]
                energy = 4 * (a != lock) + 2 * (a != b) + 3 * (b != c)
                old.append(1 << (9 - energy))
            lifted = [old[sum(((word & mask).bit_count() % 2) << i for i, mask in enumerate(masks))]
                      for word in range(1 << (k * blocks))]
            copies = 1 << ((k - 1) * blocks)
            old_hat, lift_hat = walsh(old), walsh(lifted)
            assert lift_hat[0] == copies * old_hat[0]
            for probe, value in enumerate(lift_hat):
                full_blocks = sum(1 << i for i, mask in enumerate(masks) if probe & mask == mask)
                expected_support = sum(mask for i, mask in enumerate(masks) if full_blocks & (1 << i))
                assert value == (copies * old_hat[full_blocks] if expected_support == probe else 0)
            bias = Fraction(lift_hat[masks[0]], lift_hat[0])
            assert bias == Fraction(old_hat[1], old_hat[0]) == (1 - 2 * lock) * Fraction(15, 17)
            biases.append(bias)
            # Enumerate every maximum panel missing one coordinate in every
            # block. All smaller allowed panels are projections of these tables.
            for observed in max_panels:
                distribution = {}
                for word, mass in enumerate(lifted):
                    key = word & observed
                    distribution[key] = distribution.get(key, 0) + mass
                assert len(distribution) == 1 << observed.bit_count()
                assert all(count * len(distribution) == lift_hat[0] for count in distribution.values())
        assert biases[0] == -biases[1]
        print(f"k={k}: {len(lifted)} positive masked weights per model, all {((1 << k) - 1)**blocks} "
              f"incomplete-block subsets uniform, full block biases {biases[0]} and {biases[1]}")


if __name__ == "__main__":
    selector_control()
    masked_two_body()
