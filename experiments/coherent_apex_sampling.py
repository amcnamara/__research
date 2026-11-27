"""Small positive-amplitude conversions, keeping the accepted histories explicit."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod, sqrt


def compare_coherences(histories, weights):
    """A history is (squared amplitude, remaining ancilla). All amplitudes are positive."""
    assert histories.keys() == weights.keys()
    normalizer = sum(weights.values(), Q(0))
    success = sum(p for p, _ in histories.values())
    for a, b in combinations(histories, 2):
        pa, ancilla_a = histories[a]
        pb, ancilla_b = histories[b]
        squared_element = pa * pb / success**2 if ancilla_a == ancilla_b else 0
        assert squared_element == weights[a] * weights[b] / normalizer**2
    for key, (mass, _) in histories.items():
        assert mass / success == weights[key] / normalizer
    return success


def original_image():
    # One logical exact-one row. Its first owner alone is the dummy.
    n, dummy = 3, 1
    words = range(2**n)
    ground = [b for b in words if b.bit_count() == 1]
    odds = Q(14, 13) ** ((n + 8) * 27)
    factor = {b: Q(56, 13) if b & 1 else Q(5) for b in words}
    loss = {b: (b.bit_count() - 1)**2 for b in words}
    weights = {b: factor[b] / odds**loss[b] for b in words}
    histories = {}
    before_erasure = {}
    for seed, channel in product(ground, (0, 1)):
        if channel == 1 and seed != dummy:
            continue
        candidates = words if channel else [seed]
        for b in candidates:
            if channel and not loss[b]:
                continue
            if channel:
                proposal = Q(1, 65 * len(ground) * 2**n)
                accept = 64 * 2**n * weights[b] / 5
            else:
                proposal = Q(64, 65 * len(ground))
                accept = factor[b] / 5
            assert 0 < accept <= 1 and b not in histories
            before_erasure[b] = channel
            histories[b] = (proposal * accept, channel ^ int(loss[b] > 0))
    assert before_erasure[dummy] != before_erasure[0]
    assert weights[dummy] * weights[0] > 0
    forward = compare_coherences(histories, weights)
    reverse = {b: (weights[b] * 4 / (factor[b] * sum(weights.values())), 0) for b in ground}
    backward = compare_coherences(reverse, {b: 1 for b in ground})
    assert min(forward, backward) >= Q(256, 325)
    return len(histories), len(reverse)


def path_uncomputation():
    # A length-three path from apex to t in parallel with the two-edge probe.
    # Build the microscopic input from edge weights, separately construct the
    # inverse unitary's zero-register row from prefix transition probabilities.
    sector_sums = []
    for t in (0, 1):
        amplitudes = {}
        for a, b, y in product(range(2), repeat=3):
            cuts = a + (a != b) + (b != t) + y + (y != t)
            amplitudes[a, b, y] = sqrt(2**cuts)
        norm = sqrt(sum(value**2 for value in amplitudes.values()))
        probe_sum = 4 if t else 5
        first_weights = [2**a * (5 if a == t else 4) for a in (0, 1)]
        recovered = 0.0
        flipped_phase = 0.0
        for (a, b, y), amplitude in amplitudes.items():
            first = Q(first_weights[a], sum(first_weights))
            second = Q(2**((a != b) + (b != t)), 5 if a == t else 4)
            probe = Q(2**(y + (y != t)), probe_sum)
            contribution = amplitude * sqrt(first * second * probe)
            recovered += contribution
            flipped_phase += (-1 if y else 1) * contribution
        assert abs(recovered / norm - 1) < 1e-12
        assert abs(flipped_phase / norm) < 0.99
        sector_sums.append(round(norm**2))
    assert sector_sums == [65, 56]
    return sector_sums


def routed_control():
    # Two labeled copies of a terminal predicate, each with one private copy
    # bit. A disk is faulty when its predicate fails or the copy bit is wrong.
    d, disks, alphabet, scale = 3, 2, 2, 512
    ground, dummy = (0, 3, 5), 0
    odds = scale**4
    raw_mass = {}
    for seed, channel in product(ground, (0, 1)):
        if channel and seed != dummy:
            continue
        for x in range(2**d) if channel else [seed]:
            if channel and x in ground:
                continue
            assert channel ^ int(x not in ground) == 0
            assert x not in raw_mass
            raw_mass[x] = Q(1, 65 * len(ground) * 2**d) if channel else Q(64, 65 * len(ground))

    weights = {}
    histories = {}
    all_good = {}
    bad_odds = Q(alphabet, scale**2)
    for x, proposal in raw_mass.items():
        valid = x in ground
        f = Q(5) if x & 1 else Q(56, 13)
        defaults = tuple(x >> j & 1 for j in range(disks))
        for record in product((-1, 0, 1), repeat=disks):
            labels = tuple(default if code < 0 else code for default, code in zip(defaults, record))
            corrupt = tuple(not valid or z != z0 for z, z0 in zip(labels, defaults))
            # Reconstruct the proposal registers from the measured output alone.
            rebuilt = tuple(z if flag else -1 for z, flag in zip(labels, corrupt))
            if rebuilt != record:
                continue
            assert (x, labels) not in histories
            count = sum(corrupt)
            loss = disks * int(not valid) + sum(a != b for a, b in zip(labels, defaults))
            word_weight = f * Q(1, odds**loss)
            weights[x, labels] = word_weight
            code_mass = prod((bad_odds / alphabet if j >= 0 else 1) / (1 + bad_odds) for j in record)
            g = Q(1) if valid else Q(1, 64 * 2**d)
            accept = word_weight * scale**(2 * count) / (5 * g)
            assert 0 < accept <= 1
            histories[x, labels] = (proposal * code_mass * accept,
                                    tuple(a - b for a, b in zip(record, rebuilt)))
            if loss == 0:
                assert x not in all_good and labels == defaults
                all_good[x] = word_weight * 4 / f
    assert len(weights) == 2**(d + disks)
    fw = compare_coherences(histories, weights)
    rev = {x: (v / sum(weights.values()), 0) for x, v in all_good.items()}
    bw = compare_coherences(rev, {x: 1 for x in ground})
    assert 1 / min(fw, bw) < Q(13, 10)
    return len(weights)


if __name__ == "__main__":
    print("coherent logical register sizes, forward and reverse", original_image())
    print("physical sector norms squared after inverse conditional rotations", path_uncomputation())
    print("distinct accepted routed words with clean records", routed_control())
