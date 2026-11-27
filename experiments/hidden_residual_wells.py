"""Exact switch residual, fixed-probe mask counts, and corrected raw phase."""

from collections import Counter
from itertools import combinations, product
from math import comb

from parallel_residual_boundaries import walsh


def target(n, x, w):
    # The low site of each pair reads x_i XOR w_i; its mate reads its complement.
    u = x ^ w
    return sum((1 if (u >> j) & 1 else 2) << (2*j) for j in range(n))


def switch_controls(M):
    n, T = M//2, M//4
    full = (1 << M)-1
    fixes = (1 << T)-1
    targets = [target(n, 0, w) for w in range(1 << n)]
    records = []
    for graph, K in (("complete", (16+M-1)//M), ("cycle", 2*M)):
        costs = []
        for p in range(1 << M):
            k = p.bit_count()
            if graph == "complete":
                cut = k*(M-k)
            else:
                rotated = ((p << 1) & full) | (p >> (M-1))
                cut = (p ^ rotated).bit_count()
            assert K*cut >= 8*min(k, M-k)
            costs.append((p, K*cut-(p & fixes).bit_count(), k > M//2))
        tested = 0
        for t in targets:
            for s in range(1 << M):
                difference = s ^ t
                phase0, phase1 = T+s.bit_count(), 8*difference.bit_count()
                minimum = min(phase0, phase1)
                actual = None
                for p, balance, round_to_one in costs:
                    # Start at all-zero switches. Replace the selected local
                    # terms and add the independently counted ferromagnetic cut.
                    raw = phase0+balance-(p & s).bit_count()+8*(p & difference).bit_count()
                    assert (phase1 if round_to_one else phase0) <= raw
                    actual = raw if actual is None else min(actual, raw)
                    tested += 1
                assert actual == minimum
        records.append((graph, K, tested))
    return records


def fixed_probe_control(M):
    n, T = M//2, M//4
    targets = [target(n, 0, w) for w in range(1 << n)]
    assert len(set(targets)) == len(targets) and all(t.bit_count() == n for t in targets)
    for x in range(1 << n):
        assert [target(n, x, w) for w in range(1 << n)] == [targets[x ^ w] for w in range(1 << n)]
    worst = 0
    counts = Counter()
    for s in range(1 << M):
        p = s.bit_count()
        homogeneous = [((s >> (2*j)) & 3) for j in range(n) if ((s >> (2*j)) & 3) in (0, 3)]
        j = len(homogeneous)
        mixed = n-j
        # On a mixed pair a random mask contributes 0 or 2 disagreements; a
        # homogeneous pair contributes one regardless of the mask.
        exact = (1 << j)*sum(comb(mixed, z) for z in range(mixed+1) if 8*(j+2*z) < T+p)
        observed = sum(8*(s ^ t).bit_count() < T+p for t in targets)
        assert observed == exact
        counts[observed] += 1
        worst = max(worst, observed)
    formula = max((1 << j)*sum(comb(n-j, z) for z in range(n-j+1) if 14*j+32*z < 3*n)
                  for j in range(n+1))
    assert formula == worst
    # At the optimal all-mixed Chernoff tilt, the mixed pair has at least
    # the exponential moment of 11, which in turn dominates 00.
    assert 3**7 * 29**9 <= 16**16
    return worst, counts[worst], (1 << M)*len(targets)


def recovery_controls(M):
    n, T = M//2, M//4
    size = 1 << M
    linear_min_slope = None
    tested = 0
    for u in range(1 << n):
        # Every mask orientation occurs once. A deliberately exterior-dependent
        # constant makes the clean coherent sign check sensitive to its removal.
        x = ((u << 1) | (u >> (n-1))) % (1 << n)
        t = target(n, x, x ^ u)
        offset = (x % 3) + x.bit_count()
        values, relative, corrected = [], [], []
        for s in range(size):
            d, w = (s ^ t).bit_count(), s.bit_count()
            values.append(min(T+w, 8*d))
            # i^distance i^(-weight) has the same known scalar for every exterior.
            exponent = (d-w) % 4
            assert exponent == (n+2*(s & t).bit_count()) % 4
            corrected.append((1, 0, -1, 0)[exponent])
            # This branch accesses all-one switches, separately from the
            # minimized value oracle. Subtracting its s=0 value cancels offset.
            raw, raw_zero = offset+8*d, offset+8*n
            assert (raw-raw_zero) % 8 == 0
            phase = ((raw-raw_zero)//8-w) % 4
            assert phase in (0, 2)
            relative.append(1 if phase == 0 else -1)
        peak = walsh(relative)
        assert peak[t] == size and sum(map(abs, peak)) == size
        peak = walsh(corrected)
        assert peak[t] == size*(-1)**T and sum(map(abs, peak)) == size
        # With direct access to that same raw value, ordinary single-bit
        # differences also recover the target, using M+1 word-value queries.
        base = offset+8*n
        differences = [offset+8*((1 << j) ^ t).bit_count()-base for j in range(M)]
        assert set(differences) <= {-8, 8}
        assert sum((v < 0) << j for j, v in enumerate(differences)) == t
        assert values.count(0) == 1 and values[t] == 0 and values[0] == T
        # The affine interpolant through zero and its one-bit neighbors is
        # exactly T+|s| and chooses the unique minimizer s=0.
        assert [values[1 << j]-values[0] for j in range(M)] == [1]*M
        # Also test the actual uniform least-squares degree-one projection,
        # whose slopes are proportional to these negative Walsh coefficients.
        coefficients = walsh(values)
        slopes = [-coefficients[1 << j] for j in range(M)]
        assert min(slopes) > 0
        linear_min_slope = min(slopes) if linear_min_slope is None else min(linear_min_slope, *slopes)
        tested += size
    return tested, linear_min_slope, size//2


def weighted_gauge_control():
    # Sites 0..3 are switches, 4..6 are independently chosen exterior signs.
    planted = 0b0110
    charges = [1, 2, 3, 4]
    total = sum(charges)
    def bit(x, i):
        return x >> i & 1

    def packet(a, b, spectator, desired):
        assert len({a, b, spectator}) == 3
        return [tuple(-(i + 1) if v else i + 1
                      for i, v in zip((a, b, spectator), row))
                for row in product(range(2), repeat=3) if row[0] ^ row[1] != desired]

    def raw(clauses, word):
        return sum(all(bit(word, abs(lit) - 1) == (lit < 0) for lit in row) for row in clauses)

    # In gauge coordinates the residual pair prefers disagreement, opposite the retained edge.
    residual = packet(0, 1, 5, bit(planted, 0) ^ bit(planted, 1) ^ 1)
    for i, weight in ((1, 1), (2, 3), (3, 4)):
        residual += weight * packet(i, 3 + i, 0, bit(planted, i))
    assert [max(abs(raw(residual, x) - raw(residual, x ^ (1 << i))) for x in range(128))
            for i in range(4)] == charges

    def determinant(matrix):
        if not matrix:
            return 1
        return sum((-1) ** j * v * determinant([row[:j] + row[j+1:] for row in matrix[1:]])
                   for j, v in enumerate(matrix[0]))

    results = []
    for strong in (True, False):
        edges = []
        for i, j in combinations(range(4), 2):
            capacity = ((2 * charges[i] * charges[j] + total - 1) // total
                        if strong else int(j == i + 1))
            if capacity:
                edges.append((i, j, bit(planted, i) ^ bit(planted, j), capacity))
        gauges = [g for g in range(16) if all(bit(g, i) ^ bit(g, j) == d for i, j, d, _ in edges)]
        assert gauges == sorted((planted, planted ^ 15))
        gauge = gauges[0]
        retained = []
        lap = [[0] * 4 for _ in range(4)]
        for i, j, d, capacity in edges:
            retained += capacity * packet(i, j, 6, d)
            lap[i][i] += capacity
            lap[j][j] += capacity
            lap[i][j] -= capacity
            lap[j][i] -= capacity
        matrix = [[total * lap[i][j] + 2 * charges[i] * charges[j]
                   - (2 * total * charges[i] if i == j else 0)
                   for j in range(4)] for i in range(4)]
        minors = [determinant([[matrix[i][j] for j in sub] for i in sub])
                  for n in range(1, 5) for sub in combinations(range(4), n)]
        assert len(minors) == 15 and (min(minors) >= 0) == strong
        failures = 0
        for word in range(128):
            diff = (word ^ gauge) & 15
            weight = sum(a for i, a in enumerate(charges) if bit(diff, i))
            rounded = (word & ~15) | (gauge if 2 * weight <= total else gauge ^ 15)
            cut = sum(cap for i, j, _, cap in edges if bit(diff, i) != bit(diff, j))
            assert cut == raw(retained, word) and raw(retained, rounded) == 0
            if strong:
                assert total * cut >= 2 * weight * (total - weight)
            before = raw(residual, word) + cut
            after = raw(residual, rounded)
            failures += int(after > before)
        assert (failures == 0) == strong
        results.append((len(minors), 128, failures, min(minors)))
    return results


if __name__ == "__main__":
    for M in (4, 8):
        print("sites, (switch graph, penalty, exhaustive raw configurations):", M, switch_controls(M))
    for M in (4, 8, 12):
        print("sites, worst disagreeing masks, attaining probes, probe/mask comparisons:",
              M, *fixed_probe_control(M))
        print("sites, raw phase comparisons, smallest fitted slope numerator/denominator:",
              M, *recovery_controls(M))
    print("The affine prediction chooses zero of cost M/4. Each hidden target has true cost zero.")
    print("Exact Walsh recovery uses raw all-one switch values, with equal-exterior reference subtraction.")
    print("On that same raw oracle, M+1 classical word-value queries also recover the target.")
    print("Strong/weak graph: principal minors, raw words, rounding failures, minimum minor",
          weighted_gauge_control())
