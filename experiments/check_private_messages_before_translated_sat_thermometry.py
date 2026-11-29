"""Reproduce shared- and private-coin preparation before a common thermal tilt."""

from collections import Counter
from fractions import Fraction
from math import log, sqrt

from check_correct_syndrome_thermal_weights import edge_errors


def free_energy(spectrum, rows):
    total = sum(spectrum.values())
    cold = sum(n * 256 ** (rows - loss) for loss, n in spectrum.items())
    return 1 + (log(total) - log(cold)) / (rows * log(256))


def shared_coin_control():
    # Each of the four K4 spins is the parity of thirty physical sites. Fix
    # its additive constant in each cell; all 2^12 quotient words are uniform.
    errors = [edge_errors(word << 1) for word in range(8)]
    def repeat(local):
        return sum(local << (3 * cell) for cell in range(4))

    slopes = []
    for slope in range(4):
        pattern = sum(((vertex & slope).bit_count() % 2) << (vertex - 1)
                      for vertex in (1, 2, 3))
        slopes.append(repeat(pattern))
    bent = repeat(4)  # The local quadratic v_1 v_2, equal to 1 only at v=3.
    size, rows = 4096, 24
    masks = [sum(bit << (6*cell + edge) for cell in range(4)
                 for edge, bit in enumerate(errors[(x >> (3*cell)) & 7]))
             for x in range(size)]
    losses = [mask.bit_count() for mask in masks]
    assert all(losses[bent ^ direction] == 12 for direction in slopes)

    # The sender knows the coset representative (ten shared bits). The
    # receiver privately chooses one of its four members after the single bit.
    representative = [min(x ^ v for v in slopes) for x in range(size)]
    reps = sorted(set(representative))
    assert len(reps) == 1024
    cosets = {r: tuple(r ^ v for v in slopes) for r in reps}
    unsafe = {r for r, members in cosets.items() if min(losses[x] for x in members) < 6}
    moved = {representative[r ^ bent] for r in unsafe}
    assert unsafe and unsafe.isdisjoint(moved) and len(moved) == len(unsafe)
    density = [1 - (r in unsafe) + (r in moved) for r in representative]
    assert set(density) == {0, 1, 2} and sum(density) == size
    true = Counter(losses)
    tracked = Counter()
    for x in range(size):
        if density[x]:
            tracked[losses[x]] += density[x]
    assert min(tracked) >= rows // 4
    # Every surviving coset is balanced on each individual physical row.
    for members in cosets.values():
        for edge in range(rows):
            assert sum((masks[x] >> edge) & 1 for x in members) == 2

    # Enumerate the produced relative outputs for every frame modulo V;
    # adding v in V only permutes the four equiprobable private completions.
    for g in reps:
        produced = Counter()
        for r in reps:
            relative = r ^ g
            reply = representative[relative] in unsafe
            after = relative ^ (bent if reply else 0)
            produced[representative[after]] += 1
        assert all(produced[r] == density[r] for r in reps)
    assert all(representative[g ^ v] == representative[g] for g in range(size) for v in slopes)
    variation = Fraction(sum(abs(a-1) for a in density), 2*size)
    assert variation == Fraction(len(unsafe), len(reps))
    correct, wrong = free_energy(true, rows), free_energy(tracked, rows)
    assert correct < .063 and wrong > .25
    return size, len(unsafe), variation, min(tracked), correct, wrong


def private_coin_control():
    # One cell, one stochastic message, two receiver kernels. A kernel chooses
    # a named word uniformly from its half, independent of the hidden frame.
    size, rows = 8, 6
    costs = [sum(edge_errors(x << 1)) for x in range(size)]
    cold = [256 ** (rows - cost) for cost in costs]
    base = sum(cold)
    ratios = [[Fraction(2 * sum(cold[x ^ g] for x in range(size) if x % 2 == message), base)
               for g in range(size)] for message in (0, 1)]
    assert all(sum(response) == size for response in ratios)
    outcomes = []
    for numerator in (1, 3):
        # Match the frame's low bit with probability numerator/4.
        endpoint_differences = []
        mean_ratios = []
        conditional_differences = []
        for g in range(size):
            weights = [numerator if message == g % 2 else 4 - numerator for message in (0, 1)]
            mixed = sum(Fraction(n, 4) * ratios[i][g] for i, n in enumerate(weights))
            direct = Fraction(sum(weights[x % 2] * cold[x ^ g] for x in range(size)), 2*base)
            assert mixed == direct and mixed <= sum(response[g] for response in ratios)
            assert mixed**4 > ratios[0][g]**weights[0] * ratios[1][g]**weights[1]
            endpoint_differences.append(-log(mixed) / (rows * log(256)))
            mean_ratios.append(mixed)

            # Heating the combined distribution changes the mixing weights at
            # the measured temperature. Compare a full normalized row mean.
            heated = []
            for message in (0, 1):
                terms = [(costs[x ^ g], cold[x ^ g]) for x in range(size) if x % 2 == message]
                heated.append((sum(c*w for c, w in terms), rows * sum(w for _, w in terms)))
            before = Fraction(sum(n*p for n, (p, _) in zip(weights, heated)),
                              sum(n*z for n, (_, z) in zip(weights, heated)))
            after = sum(Fraction(n, 4)*Fraction(p, z) for n, (p, z) in zip(weights, heated))
            assert before != after
            conditional_differences.append(float(after - before))
        ratio = sum(mean_ratios) / size
        gap = sum(endpoint_differences) / size
        assert ratio <= 2 and gap >= -log(2) / (rows * log(256))
        # On this quotient X records every visible degree of freedom. Each
        # conditional receiver kernel has entropy deficit ln 2.
        match = Fraction(numerator, 4)
        entropy = float(match)*log(2*match) + float(1-match)*log(2*(1-match))
        frame_information = entropy
        influence = 3 * 3**2 / (2 * rows**2)
        envelope = sqrt(influence) * (sqrt(entropy + log(2)) + sqrt(frame_information))
        assert gap <= envelope
        outcomes.append((float(ratio), gap, conditional_differences[0]))
    assert outcomes[0][1] > 0 > outcomes[1][1]
    return outcomes


if __name__ == "__main__":
    print("Shared frames, deleted cosets, hot TV, loss floor, genuine and shifted risks",
          shared_coin_control())
    print("Private mean mass ratios, free-energy shifts and post-normalization discrepancies",
          private_coin_control())
