"""Compare weak-pair rounding, physical first moments and witness scores to literal tables."""

from collections import Counter
from fractions import Fraction as Q
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_collinear_projective_port_prices import one_clause_histograms
from check_decoding_mutually_dependent_projective_ports import join_signed_blocks
from check_recovering_signed_five_row_paths import scramble
from cyclic_quotient_descent import divide, mul
from estimating_full_projective_means_from_the_weak_pair_table import (
    NativeWeakPairMean, WeakPairTable, energy_census, estimate_port_mean, thermal_mean,
)
from programming_cuts_with_projective_point_pins import PinnedCut
from projective_line_native_profiles import ProjectiveLines
from relative_quotient_padding import irreducible
from removing_all_pins_from_a_projective_cut_source import ExteriorProjectivePrint
from transporting_full_projective_laws_through_weak_sites import WeakProjectiveSites, measured_model


def dense_fixture():
    rng = Random(7925)
    g = ProjectiveLines(9)
    sites = tuple(range(256, 272))
    weak = set(sites)
    errors = {g.line_index(a, b) for i, a in enumerate(sites) for b in sites[i + 1:] if rng.randrange(2)}
    for a in sites:
        margin = 2 * rng.randrange(-2, 3) + 1
        remaining = (g.order // 2 - 1 - margin) // 2 - sum(j in errors for j in
                        (g.line_index(a, b) for b in sites if b != a))
        singleton = [g.line_index(a, b) for b in range(1, g.order)
                     if b < (a ^ b) and b not in weak and (a ^ b) not in weak]
        errors.update(rng.sample(singleton, remaining))
    model = WeakProjectiveSites(g, sum(1 << j for j in errors), 0, Q(1, 32), sites)
    assert model.switch() is None and 4 * model.slope6 >= g.order
    table = WeakPairTable(model)
    full = [table.loss(w) for w in range(1 << len(sites))]
    for mask, loss in enumerate(full):
        assert model.loss(table.port_word(mask)) == loss
    opt = min(full)
    target = full.index(opt)
    spins = [1 - 2 * ((target >> j) & 1) for j in range(16)]
    assert full[0] > opt
    k, m, modulus = 16, 4, irreducible(4)
    totals = []
    hybrids = 0
    for a in range(k):
        values = [divide(mul(a, j), modulus)[1] for j in range(m)]
        for b in range(k):
            sample = Counter(value ^ b for value in values)
            rounded = table.sequential_word(sample.items(), spins, k, m)
            errors = []
            for i, row in enumerate(table.pairs):
                estimate = Q(k, m) * sum(weight * row[j] * spins[j] for j, weight in sample.items() if j > i)
                truth = sum(row[j] * spins[j] for j in range(i + 1, k))
                errors.append(abs(estimate - truth))
                mask = (1 << (i + 1)) - 1
                after = (rounded & mask) | (target & ~mask)
                before = (after & ~(1 << i)) | (target & (1 << i))
                assert table.loss(after) - table.loss(before) <= errors[-1]
                hybrids += 1
            assert table.loss(rounded) - opt <= sum(errors)
            totals.append(sum(errors))
    assert sum(totals) <= len(totals) * k**2 // 2
    result = estimate_port_mean(model, 1)
    assert result.method == "weak pair optimization" and result.excess_bound == 128
    assert model.loss(result.port_word) == result.port_loss <= opt + result.excess_bound
    true_weak_mean = thermal_mean(Counter(full), model.ratio)
    assert abs(result.value - true_weak_mean) + Q(len(g.lines) * len(model.strong), model.den) <= result.radius
    return len(full), hybrids, full[0], opt, result.port_loss, max(totals)


def boundary_methods():
    models = (WeakProjectiveSites(ProjectiveLines(4), 0, 0, Q(1, 2), (1,)),
              WeakProjectiveSites(ProjectiveLines(7), 0, 0, Q(1, 4), (64, 65, 66, 67)))
    outputs = []
    for model, label in zip(models, ("full orbit census", "weak thermal census")):
        result = estimate_port_mean(model, Q(1, 50))
        assert result.method == label and result.radius <= Q((len(model.weak) + 1)**2, 50)
        if label == "full orbit census":
            hist = Counter(model.loss(w) for w in range(1 << model.g.points))
        else:
            hist = Counter(model.loss(WeakPairTable(model).port_word(w)) for w in range(1 << len(model.weak)))
        assert result.value == thermal_mean(hist, model.ratio)
        assert result.port_loss == min(hist)
        outputs.append((len(hist), sum(hist.values())))
    return outputs


def direct_blocks(decorated, joined, t):
    profiles = one_clause_histograms(decorated)
    atom = [profiles[(1 << j) - 1] for j in range(4)]
    mass = [sum(n * t**e for e, n in h.items()) for h in atom]
    mu = [sum(n * e * t**e for e, n in h.items()) / z for h, z in zip(atom, mass)]
    z = (mass[1]**3 * mass[3], mass[0] * mass[2]**3)
    mean = (3 * mu[1] + mu[3], mu[0] + 3 * mu[2])
    if not joined:
        return z, mean
    inner = ProjectiveLines(4)
    masses, means = [], []
    for bit in range(2):
        hist = Counter(inner.syndrome((w << 3) + bit).bit_count() for w in range(1 << 12))
        weights = [(e, n * z[1]**e * z[0]**(35 - e)) for e, n in hist.items()]
        total = sum(v for _, v in weights)
        masses.append(total)
        means.append(sum(v * (e * mean[1] + (35 - e) * mean[0]) for e, v in weights) / total)
    return masses, means


def physical_means():
    rng = Random(29731)
    g = ProjectiveLines(3)
    signs = g.syndrome(65)
    hist = Counter((g.syndrome(w) ^ signs).bit_count() for w in range(1 << g.points))
    checked = scores = 0
    for joined in (False, True):
        rows = join_signed_blocks(g, signs, rng) if joined else g.raw_rows(signs)
        for decorated in (False, True):
            t = Q(1, 2)
            printed, _ = scramble(rows, decorated, rng)
            estimator = NativeWeakPairMean.from_printed(printed, t, joined=joined)
            result = estimator.estimate(Q(1, 100))
            z, mu = direct_blocks(decorated, joined, t)
            weights = [(e, n * z[1]**e * z[0]**(7 - e)) for e, n in hist.items()]
            true = sum(v * (e * mu[1] + (7 - e) * mu[0]) for e, v in weights)
            true /= sum(v for _, v in weights) * len(printed)
            assert result.radius == 0 and result.value == true
            word = estimator.complete(result.port_word)
            assert direct_loss(printed, word) == result.port_loss == 0
            flat = NativeWeakPairMean.from_printed(printed, 1, joined=joined)
            assert flat.estimate(Q(1, 100)).value == Q(1, 8)
            checked += 1
            scores += len(printed)
    return checked, scores


def actual_zero_pin_cut():
    cut = PinnedCut(2, [(0, 1)])
    source = ExteriorProjectivePrint(cut.geometry, cut.pins)
    g = ProjectiveLines(source.order.bit_length() - 1)
    signs, _ = source.point_stars
    model = measured_model(g, signs, Q(1, 256), require_pairs=True)
    assert set(model.weak) == set(source.balance) and model.sum_free
    counts, _, best = energy_census(model, model.weak, model.center)
    assert best == source.constant + cut.baseline_loss - cut.length**2
    result = estimate_port_mean(model, Q(1, 16))
    assert best <= result.port_loss <= best + result.excess_bound
    assert abs(result.value - thermal_mean(counts, model.ratio)) <= result.radius
    # Check the input under an incremental, nonadditive sign frame as well.
    frame = (1 << 2) | (1 << 199) | (1 << 431)
    framed = measured_model(g, signs ^ g.syndrome(frame), model.ratio, require_pairs=True)
    other = estimate_port_mean(framed, Q(1, 16))
    assert other.port_loss == result.port_loss == (g.syndrome(other.port_word ^ frame) ^ signs).bit_count()
    return g.points, len(model.weak), len(g.lines), best, result.port_loss


if __name__ == "__main__":
    print("complete quadratic words, sequential hybrid checks, seed/optimum/returned loss, worst error sum",
          dense_fixture(), flush=True)
    print("complete and weak thermal census controls", boundary_methods(), flush=True)
    print("literal full mean matches and lifted microscopic row scores", physical_means(), flush=True)
    print("zero-pin cut points, recovered weak set size, signed lines, optimum, word loss",
          actual_zero_pin_cut(), flush=True)
