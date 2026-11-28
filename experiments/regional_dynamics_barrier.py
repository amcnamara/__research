"""Exact controls for bounded Gibbs moves on two joined equality expanders."""

from fractions import Fraction

from sampler_local_views import joined_edges, mgg_edges


def cut(word, edges):
    return sum(((word >> u) ^ (word >> v)) & 1 for u, v in edges)


def heat_bath(masses, weights, block):
    """Resample two spins jointly at fixed exterior, also for a killed sublaw."""
    result = [Fraction(0)] * len(masses)
    left, right = (1 << v for v in block)
    for exterior in range(len(masses)):
        if exterior & (left | right):
            continue
        fiber = (exterior, exterior | left, exterior | right, exterior | left | right)
        scale = sum(masses[x] for x in fiber) / sum(weights[x] for x in fiber)
        for x in fiber:
            result[x] = scale * weights[x]
    return result


def check_finite_walk():
    # A scaled control: two four-site tori with one matching edge.
    region = 4
    edges = joined_edges(2)
    ratio = Fraction(1, 8)
    weights = [ratio ** cut(x, edges) for x in range(1 << (2 * region))]
    mixed = 0b11110000
    blocks = [(4, 5), (0, 1), (6, 7), (2, 3), (1, 4), (3, 6)] * 2
    results = []
    for start, mask in ((0, mixed), (255, 0b00001111)):
        # With moves of size two, avoiding regional distances 1 through 3
        # would require jumping directly between distances zero and four.
        layer = [1 <= ((x ^ start) & mask).bit_count() <= 3 for x in range(len(weights))]
        layer_weight = sum(w for w, inside in zip(weights, layer) if inside)
        law = [Fraction(x == start) for x in range(len(weights))]
        avoiding = law.copy()
        for step, block in enumerate(blocks, start=1):
            assert heat_bath(weights, weights, block) == weights
            law = heat_bath(law, weights, block)
            avoiding = heat_bath(avoiding, weights, block)
            avoiding = [0 if inside else p for p, inside in zip(avoiding, layer)]
            assert sum(law) == 1 and all(p <= w for p, w in zip(law, weights))
            assert avoiding[mixed] == 0
            assert law[mixed] <= 1 - sum(avoiding) <= step * layer_weight
        assert 0 < law[mixed] < len(blocks) * layer_weight < 1
        results.append(float(1 - sum(avoiding)))
    return results


def check_cuts_and_constants():
    cases = 0
    for side in (2, 3, 4):
        size = side**2
        edges = mgg_edges(side)
        for word in range(1 << size):
            ones = word.bit_count()
            assert 10 * size * cut(word, edges) >= 9 * ones * (size - ones)
            cases += 1
    overhead = Fraction(101, 100) * Fraction(401, 400)
    thermal_sum = 1 + Fraction(1, 2**42)
    assert overhead**2048 < 2**37 and thermal_sum**2560 < 2
    gap = Fraction(27, 512) - Fraction(2, 64)
    assert 95 * gap - Fraction(3, 8) - Fraction(37, 32) - Fraction(1, 512) > Fraction(1, 2)
    assert 95 * Fraction(7, 512) - Fraction(37, 32) > Fraction(1, 8)
    return cases


def check_split_kernel():
    edges = joined_edges(2)
    energies = [cut(x, edges) for x in range(256)]
    ratio = Fraction(1, 8)
    region, held = 0b11110000, 1 << 5
    seam = cut(held, edges)
    for x, energy in enumerate(energies):
        intermediate = x ^ (region ^ held)
        final = x ^ region
        first = ratio ** max(0, energies[intermediate] - energy)
        second = ratio ** max(0, energies[final] - energies[intermediate])
        flipped_weight = ratio ** (energies[final] - energy)
        heat_flip = flipped_weight / (1 + flipped_weight)
        assert first * second >= ratio**seam * min(1, flipped_weight)
        assert first * second / 2 >= ratio**seam * heat_flip / 2
    return len(energies)


def split_examples():
    for side in (64, 128):
        size = side**2
        edges = joined_edges(side)
        # Keep a small set of nonmatching sites in the right region unchanged.
        eligible = (size + v for v in range(size) if v % 64)
        held = {next(eligible) for _ in range(size // 4096)}
        region = set(range(size, 2 * size))
        moved = region - held

        def boundary(vertices):
            return sum((u in vertices) != (v in vertices) for u, v in edges)

        mixed_energy, seam, intermediate = (boundary(s) for s in (region, held, moved))
        assert mixed_energy == size // 64 and seam <= 8 * len(held)
        assert intermediate == mixed_energy + seam
        yield size, len(held), intermediate, mixed_energy


if __name__ == "__main__":
    print(f"Verified the spectral cut inequality on {check_cuts_and_constants():,} subsets and both physical exponents.")
    for start, hit in zip(("zero", "one"), check_finite_walk()):
        print(f"Two four-site tori, start {start}: 12 exact block updates, layer hit probability {hit:.8g}.")
    print(f"Verified the split orientation move from all {check_split_kernel()} small-source words.")
    for size, held, intermediate, final in split_examples():
        print(f"Region size {size}, held sites {held}: intermediate cut {intermediate}, mixed cut {final}.")
