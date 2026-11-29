"""Exact controls for the right-correlation audit. Run with Python 3.10+."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import lcm, prod
from random import Random


def walsh(values):
    result = list(values)
    stride = 1
    while stride < len(result):
        for start in range(0, len(result), 2 * stride):
            for i in range(start, start + stride):
                lo, hi = result[i], result[i + stride]
                result[i], result[i + stride] = lo + hi, lo - hi
        stride *= 2
    return tuple(F(entry, len(result)) for entry in result)


def set_bits(mask):
    return tuple(i for i in range(mask.bit_length()) if (mask >> i) & 1)


def all_subsets(mask):
    current = mask
    while True:
        yield current
        if not current:
            return
        current = (current - 1) & mask


def folded_column(raw, labels):
    """Expand actual common full-mask addresses on one satisfying domain."""
    domain = sum(1 << y for y in labels)
    values = []
    addresses = set()
    for local in range(1 << len(labels)):
        full = sum(1 << labels[i] for i in set_bits(local))
        address = min(full, domain ^ full)
        addresses.add(address)
        values.append(raw[address] if address == full else -raw[address])
    assert all(v == -values[-1 - i] for i, v in enumerate(values))
    return values, addresses


def literal_pair_law(column, projection, f, noise):
    """Average all g1 and all optional flips. f bit 1 means +1."""
    width = len(projection)
    forced = sum(1 << i for i, x in enumerate(projection) if (f >> x) & 1)
    optional = ((1 << width) - 1) ^ forced
    counts = Counter()
    for chosen in all_subsets(optional):
        mask = forced | chosen
        weight = (noise.numerator ** chosen.bit_count()
                  * (noise.denominator - noise.numerator)
                  ** (optional.bit_count() - chosen.bit_count()))
        for g1, answer in enumerate(column):
            counts[answer, column[g1 ^ mask]] += weight
    den = len(column) * noise.denominator ** optional.bit_count()
    assert sum(counts.values()) == den
    assert all(counts[a, b] == counts[-a, -b] for a, b in product((-1, 1), repeat=2))
    corr = sum(a * b * count for (a, b), count in counts.items()) / F(den)
    tv = sum(abs(F(counts[a, b], den) - F(1, 4))
             for a, b in product((-1, 1), repeat=2)) / 2
    assert tv == abs(corr) / 2
    return corr


def sign(x):
    return 1 if x >= 0 else -1


def one_round(raw, forbidden, noise):
    tables, right_answers, shared = {}, {}, Counter()
    literal_cases = 0
    for r, missing in enumerate(forbidden):
        labels = tuple(y for y in range(8) if y != missing)
        column, addresses = folded_column(raw, labels)
        shared.update(addresses)
        spectrum = {beta: coef**2 for beta, coef in enumerate(walsh(column)) if coef}
        assert sum(spectrum.values()) == 1
        assert all(beta.bit_count() % 2 for beta in spectrum)
        answers = Counter()
        for beta, mass in spectrum.items():
            for index in set_bits(beta):
                answers[labels[index]] += mass / beta.bit_count()
        assert sum(answers.values()) == 1 and answers[missing] == 0
        right_answers[r] = answers
        for u in range(3):
            projection = [y >> u & 1 for y in labels]
            entries = []
            reconstructed = [F(0)] * 4
            for beta, mass in spectrum.items():
                fibers = Counter(projection[i] for i in set_bits(beta))
                image = sum(1 << x for x in fibers)
                channel = [prod((-1)**s if (f >> x) & 1 else (1 - 2 * noise)**s
                                for x, s in fibers.items()) for f in range(4)]
                coeff = walsh(channel)
                norm_square = prod((1 + (1 - 2 * noise)**(2 * s)) / 2
                                   for s in fibers.values())
                assert sum(c*c for c in coeff) == norm_square
                assert all(not c or alpha & ~image == 0 for alpha, c in enumerate(coeff))
                assert -min(F(1, 2), noise * beta.bit_count()) <= coeff[0] <= 0
                for f, k in enumerate(channel):
                    reconstructed[f] += mass * k
                entries.append((beta.bit_count(), mass, image, coeff))
            direct = tuple(literal_pair_law(column, projection, f, noise) for f in range(4))
            assert tuple(reconstructed) == direct
            literal_cases += len(direct)
            tables[r, u] = direct, entries
    assert max(shared.values()) == len(forbidden)
    return tables, right_answers, literal_cases


def decoded_game(tables, right_answers, num_marks, mark_weights):
    """Build local answer tables, then play with independent private randomness."""
    means = defaultdict(lambda: [F(0)] * 4)
    for (r, u), (corr, _) in tables.items():
        for j, w in mark_weights(r, u):
            for f, value in enumerate(corr):
                means[u, j][f] += w * value
    tests, left_answers = {}, {}
    for u in range(3):
        answers = Counter()
        for j in range(num_marks):
            tester = walsh([sign(x) for x in means[u, j]])
            tests[u, j] = tester
            for alpha, c in enumerate(tester):
                labels = set_bits(alpha) or (0,)
                for x in labels:
                    answers[x] += c**2 / (len(labels) * num_marks)
        assert sum(answers.values()) == 1
        left_answers[u] = answers

    win = sum(py * left_answers[u][(y >> u) & 1]
              for r, u in tables for y, py in right_answers[r].items()) / len(tables)
    for cutoff in (2, 4, 6, 8):
        projected_mass = F(0)
        low = F(0)
        proxy_mass = F(0)
        actual_tail = F(0)
        good_mass = F(0)
        joint_likelihoods = []
        prior = Counter()
        num_right = len(right_answers)
        for r, u in tables:
            for j, w in mark_weights(r, u):
                prior[u, j] += w / num_right
        for (r, u), (_, entries) in tables.items():
            laws = dict(mark_weights(r, u))
            for j in range(num_marks):
                w = laws.get(j, F(0))
                baseline = prior[u, j]
                if w:
                    joint_likelihoods.append((w / len(tables), w / baseline))
                if w > 3 * baseline:
                    actual_tail += w / len(tables)
                tester = tests[u, j]
                for size, mass, image, coeff in entries:
                    if size < cutoff:
                        for alpha in all_subsets(image):
                            if alpha == 0:
                                continue
                            projected_mass += w * mass * tester[alpha]**2 / len(tables)
                            proxy_mass += baseline * mass * tester[alpha]**2 / len(tables)
                            if w <= 3 * baseline:
                                good_mass += w * mass * tester[alpha]**2 / len(tables)
                            low += w * mass * tester[alpha] * coeff[alpha] / len(tables)
        assert low**2 <= projected_mass <= num_marks * cutoff * win
        assert good_mass <= 3 * proxy_mass
        # Recompute the actual game for a locally sampled mark with law J|U.
        proxy_win = F(0)
        for r, u in tables:
            for j in range(num_marks):
                for alpha, coefficient in enumerate(tests[u, j]):
                    labels = set_bits(alpha) or (0,)
                    hit = sum(py for y, py in right_answers[r].items() if (y >> u & 1) in labels)
                    proxy_win += prior[u, j] * coefficient**2 * hit / (len(labels) * len(tables))
        assert proxy_mass <= cutoff * proxy_win
        common = lcm(*(p.denominator for p, ratio in joint_likelihoods))
        exp_scaled_info = prod(ratio**int(common * p) for p, ratio in joint_likelihoods)
        # 9/8 > 3/e. This stronger finite control uses rational powers only.
        assert exp_scaled_info >= F(9, 8)**int(common * actual_tail)
    return 4


def even_maximizer():
    # Three disjoint copies, conditioning on the selected variable of each.
    # Each copy has five proper clauses on its three bits (one repeated).
    forbidden = (7, 7, 6, 5, 4)
    noise = F(1, 8)
    step = noise**71 / 2**35
    levels = [noise * step**i for i in range(8)]
    mean_noise = sum(levels) / len(levels)
    assert mean_noise > F(1, 126)
    partitions = 0
    even_probe = None
    for selected in product(range(3), repeat=3):
        projected = Counter()
        for clauses in product(forbidden, repeat=3):
            highest = tuple(6 if missing == 7 else 7 for missing in clauses)
            x = sum(((y >> u) & 1) << i for i, (y, u) in enumerate(zip(highest, selected)))
            projected[x] += 1
        assert sum(projected.values()) == 125
        responses, abs_given_bit = [], F(0)
        for f in range(256):
            plus = sum(count for x, count in projected.items() if (f >> x) & 1)
            avg = F(-plus + (125 - plus) * (1 - 2 * mean_noise), 125)
            responses.append(sign(avg))
            abs_given_bit += F(plus + (125 - plus) * (1 - 2 * mean_noise), 125 * 256)
        assert abs_given_bit == 1 - mean_noise
        if selected == (0, 0, 0):
            assert [projected[x] for x in range(8)] == [8, 12, 12, 18, 12, 18, 18, 27]
            f = sum(1 << x for x in (0, 3, 5, 6))
            assert responses[f] == responses[255 ^ f] == -1
            assert responses[0] == 1 and responses[-1] == -1
            coeffs = walsh(responses)
            even_probe = sum(c*c for a, c in enumerate(coeffs)
                             if a and not a.bit_count() % 2)
            assert even_probe == F(31, 1024)
        partitions += len(responses)
    return partitions, even_probe


def marked_star():
    banks = ((0, 1, 1, 0, 0, 1), (1, 1, 1, 1, 0, 0), (0, 0, 1, 0, 0, 0))
    size = len(banks[0])
    # Two positive rows, one negative. Each prototype has its complement.
    lists = (((0, 1, 0, 0), (1, 2, 1, 1)), ((1, 0, 1, 0), (2, 0, 0, 1)))
    left, right = [], []
    for prototypes, table in zip(lists, (left, right)):
        for i, j in product(range(size), repeat=2):
            outcomes = []
            for n1, n2, mark, phase in prototypes:
                word = 2 * banks[n1][i] + (banks[n2][j] ^ phase)
                outcomes.extend(((mark, word), (mark, word ^ 3)))
            table.append(outcomes)

    def metric(hist, width):
        total = sum(hist.values())
        marginal = Counter()
        for (mark, word), weight in hist.items():
            marginal[mark] += weight
        domain_size = 4**width
        return sum(abs(F(hist[mark, word], total) - F(mass, total * domain_size))
                   for mark, mass in marginal.items() for word in range(domain_size)) / 2

    single = [Counter(x for cell in side for x in cell) for side in (left, right)]
    independent = Counter()
    for (i, r), (j, s), (k, t) in product(single[0], single[0], single[1]):
        independent[(i, j, k), 16*r + 4*s + t] += (
            single[0][i, r] * single[0][j, s] * single[1][k, t])
    assert metric(independent, 3) <= 2 * metric(single[0], 1) + metric(single[1], 1)
    injected = Counter()
    injections = 0
    for i, j, k, l, m, n in permutations(range(size), 6):
        for (a, r), (b, s), (c, t) in product(
                left[size*i + j], left[size*k + l], right[size*m + n]):
            injected[(a, b, c), 16*r + 4*s + t] += 1
        injections += 1
    assert metric(injected, 3) <= metric(independent, 3) + 1 - F(injections, size**6)
    for marks in product(range(2), repeat=3):
        assert (sum(injected[marks, word] for word in range(64)) * sum(independent.values())
                == sum(independent[marks, word] for word in range(64)) * sum(injected.values()))
    return sum(injected.values())


def main():
    rng = Random(613)
    forbidden = (3, 4, 5, 6, 7)
    proofs = [(1,) * 256,
              tuple((-1)**((g & 7).bit_count()) for g in range(256)),
              *(tuple(rng.choice((-1, 1)) for _ in range(256)) for _ in range(3))]
    literal_cases = game_cases = 0
    for raw, noise in product(proofs, (F(1, 8), F(1, 4))):
        tables, answers, cases = one_round(raw, forbidden, noise)
        literal_cases += cases
        game_cases += decoded_game(tables, answers, 1, lambda r, u: [(0, F(1))])
        game_cases += decoded_game(tables, answers, 2, lambda r, u: [((r + u) % 2, F(1))])
        game_cases += decoded_game(tables, answers, 3, lambda r, u: [
            ((r + u) % 3, F(1, 3)), ((r + u + 1) % 3, F(2, 3))])
        game_cases += decoded_game(tables, answers, 5, lambda r, u: [(r, F(1))])
    partitions, even = even_maximizer()
    print(f"{literal_cases} literal correlations, {game_cases} local-decoder cutoffs, "
          f"{partitions} conditioned three-question tables, {marked_star()} marked injections; "
          f"nonempty even Fourier mass {even}")


if __name__ == "__main__":
    main()
