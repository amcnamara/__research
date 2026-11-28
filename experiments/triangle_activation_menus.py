"""Exact finite controls for sparse activation menus on equal-spin triangles."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from math import ceil, comb


Q_NONZERO = F(12, 37)
P_RETAIN = F(3, 4)
RATE_POWER = F(37**37, 2**56 * 25**25)  # 2^(37 I_*).


def target_set(k, s):
    return Q_NONZERO**s * (1 - Q_NONZERO)**(k - s)


def mask_layer(s, m):
    return comb(m, s) * F(3**s, 4**m) if s <= m else F(0)


def mask_size(k, s):
    if s <= k * Q_NONZERO:
        return s + ceil(F(4 * k, 37))
    return min(k, ceil(s / P_RETAIN))


def check_spin_law():
    words = 0
    for k in range(1, 4):
        edges = [(3*i + j, 3*i + (j+1) % 3) for i in range(k) for j in range(3)]
        edges += [(3*i + 2, 3*i + 3) for i in range(k-1)]
        mass = defaultdict(F)
        for word in range(1 << (3*k)):
            walls = sum(((word >> a) ^ (word >> b)) & 1 for a, b in edges)
            support = sum(1 << i for i in range(k) if ((word >> (3*i)) & 7) not in (0, 7))
            mass[support] += F(2, 5)**walls
            words += 1
        total = sum(mass.values())
        for support in range(1 << k):
            assert mass[support] / total == target_set(k, support.bit_count())
    return words


def check_layers():
    count = 0
    for k in [*range(1, 65), 96, 128, 256]:
        rate_power = RATE_POWER**k
        for s in range(k+1):
            m = mask_size(k, s)
            assert s <= m <= k
            binom = comb(k, s)
            ratio = F(binom, comb(m, s))
            assert (ratio / (k+1))**37 <= rate_power
            assert 4 * (k+1) * mask_layer(s, m) >= binom * target_set(k, s)
            count += 1
    assert 2**(558*37) < RATE_POWER**1000 < 2**(559*37)
    return count


def greedy_layer(layer, masks):
    # A bit in each incidence integer corresponds to one observed support.
    incidence = {mask: sum(1 << i for i, support in enumerate(layer) if support & mask == support)
                 for mask in masks}
    uncovered = (1 << len(layer)) - 1
    chosen = []
    while uncovered:
        mask = max(masks, key=lambda a: (uncovered & incidence[a]).bit_count())
        assert incidence[mask] & uncovered
        uncovered &= ~incidence[mask]
        chosen.append(mask)
    return chosen


def output_mass(k, weights):
    scaled = {mask: weight / 4**mask.bit_count() for mask, weight in weights.items()}
    return [3**s.bit_count() * sum(v for mask, v in scaled.items() if mask & s == s)
            for s in range(1 << k)]


def greedy_control(k):
    layers = [[m for m in range(1 << k) if m.bit_count() == s] for s in range(k+1)]
    weights = Counter()
    for s, layer in enumerate(layers):
        m = mask_size(k, s)
        selected = greedy_layer(layer, layers[m])
        assert len(selected) * comb(m, s) <= (k+2) * comb(k, s)
        for mask in selected:
            weights[mask] += F(1, (k+1) * len(selected))
    assert sum(weights.values()) == 1
    proposal = output_mass(k, weights)
    assert sum(proposal) == 1
    target = [target_set(k, s.bit_count()) for s in range(1 << k)]
    assert all(p <= 4 * (k+1)**2 * (k+2) * z for p, z in zip(target, proposal))
    moment = sum(p**2/z for p, z in zip(target, proposal))
    return len(weights), moment


def converse_control():
    comparisons = 0
    for k in range(1, 4):
        full = (1 << k) - 1
        target = [target_set(k, s.bit_count()) for s in range(1 << k)]
        for menu_bits in range(1 << full):
            menu = [mask for mask in range(full) if (menu_bits >> mask) & 1] + [full]
            for weights in ([1] * len(menu), [mask + 1 for mask in menu]):
                norm = sum(weights)
                proposal = output_mass(k, {a: F(w, norm) for a, w in zip(menu, weights)})
                moment = sum(p**2/z for p, z in zip(target, proposal))
                for m in range(k):
                    for s in range(m+1):
                        binom = comb(k, s)
                        remaining = max(0, binom - len(menu) * comb(m, s))
                        far_mass = target_set(k, s) * remaining
                        wide = max(mask_layer(s, ell) for ell in range(m+1, k+1))
                        assert moment * wide >= far_mass**2
                        comparisons += 1
    k, s, m = 4096, 1328, 1947
    assert s <= P_RETAIN * (m + 1)
    assert comb(k, s) > 2**1965 * comb(m, s)
    layer = comb(k, s) * target_set(k, s)
    assert layer**2 > 4 * (k+1)**2 * mask_layer(s, m+1)
    return comparisons


def unique_exact_weights():
    count = 0
    for k in range(1, 9):
        scaled = {}
        for size in reversed(range(k+1)):
            for s in range(1 << k):
                if s.bit_count() != size:
                    continue
                supersets = sum(v for a, v in scaled.items() if a & s == s)
                scaled[s] = target_set(k, size) / 3**size - supersets
                weight = scaled[s] * 4**size
                assert weight == F(16, 37)**size * F(21, 37)**(k-size) > 0
                count += 1
    return count


if __name__ == "__main__":
    words = check_spin_law()
    layers = check_layers()
    cases = converse_control()
    exact = unique_exact_weights()
    for k in range(1, 11):
        entries, moment = greedy_control(k)
    print(f"Verified {words} spin words, {layers} layers and {cases} finite converse comparisons.")
    print(f"Recovered all {exact} exact weights through eight triangles.")
    print(f"At k={k} the greedy menu uses {entries} patterns and has C={float(moment):.8f}.")
