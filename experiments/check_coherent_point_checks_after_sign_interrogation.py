"""Literal two-oracle rotations, adaptive null histories and exact finite-gate decoding."""

from collections import Counter
from fractions import Fraction as F
from math import asin, comb, pi, sin, sqrt
from random import Random

from check_sat_loss_at_five_row_junctions import literal_masks, loss
from coherent_point_checks_after_sign_interrogation import (
    CoherentPointWitness, PrintedPointAccess, optimal_hit, reflect_degree, rotations,
    rotations_for_target, saturation_plan,
)
from coherent_sign_reads_for_a_hidden_witness import TagInterrogation
from completing_balanced_physical_witnesses import affine_chain
from eight_checked_tags_on_minimal_separators import eight_hit
from heralded_parity_queries import volume, walsh
from native_witness_weights_on_the_common_template import registered_error
from one_hidden_witness_and_latin_source_operations import outlier_source, outlier_word
from passive_packet_perfect_sample import coin
from retained_witnesses_for_exact_balanced_completion import AffineWitnesses, partition_source
from sixteen_tag_stars_after_coherent_reads import floor_log2


def arithmetic():
    matrices, thresholds = 0, 0
    for den in range(2, 40):
        for num in range(1, den+1):
            h = F(num, den)
            theta = asin(sqrt(h))
            for s, good, bad in rotations(h, 10):
                assert h*good**2+(1-h)*bad**2 == 1
                expected = sin(min(pi/2, (2*s+1)*theta))**2
                assert abs(float(optimal_hit(h, s))-expected) < 1e-12
                for p in (F(1, 2), F(1, 5), F(1, 65)):
                    used, hit = rotations_for_target(h, s, p)
                    assert used <= s and max(0, p-hit) == max(0, p-optimal_hit(h, s))
                    thresholds += 1
                matrices += 1
    return matrices, thresholds


def native_rotations():
    rng = Random(482300)
    n, base, common = affine_chain(1)
    code = AffineWitnesses(n, base)
    p, guide_weight = F(1, code.size+1), F(3, (code.size+1)**2)
    counts = Counter()
    for k in range(3, 8):
        N = 1 << k
        for secret in range(N):
            _, rows = outlier_source(n, base, k, secret)
            masks = literal_masks(rows)
            access = PrintedPointAccess(rows, len(base), n, k)
            special = outlier_word(n, k, secret)
            for tag in range(N):
                assert access.basis_xor(tag, 1) == (1 ^ int(tag == secret))
            for b in (0, 1, 2):
                circuit = TagInterrogation(k, b)
                start = access.calls
                state = circuit.amplitudes(access)
                assert access.calls == start+b
                D, h = circuit.volume, circuit.hit
                for s, good, bad in rotations(h, 3):
                    scalar = N**s
                    for guess, a in enumerate(state):
                        old = circuit.kernel((secret^guess).bit_count())
                        assert a == scalar*old*(good if guess == secret else bad)
                    mass = sum(a*a for a in state)
                    assert mass == N*D*scalar**2 and F(state[secret]**2, mass) == h*good**2
                    counts['actual translated amplitudes'] += N
                    if s < 3:
                        pc = access.point_calls
                        access.mark(state)
                        state = reflect_degree(state, b)
                        assert access.point_calls == pc+1 and access.calls == start+b
                for budget in (0, 1, 3):
                    sampler = CoherentPointWitness(n, k, code.size+1, b, budget)
                    assert sampler.guide_price(guide_weight) == max(0, p-optimal_hit(h, budget))/guide_weight
                    checks = 0

                    def point(word):
                        nonlocal checks
                        checks += 1
                        good_word = not loss(masks, word)
                        assert good_word == (word == special)
                        return good_word

                    def guide(r):
                        return special if coin(guide_weight, r) else common(r)

                    before, points = access.calls, access.point_calls
                    word = sampler.draw(common, guide, access, point, rng)
                    assert not loss(masks, word) and checks <= 1
                    assert access.calls-before <= b and access.point_calls-points <= budget
                    counts['corrected native draws'] += 1
            counts['forward and reversed literal row evaluations'] += access.basis_row_evaluations
    return dict(counts)


def hadamard_bit(state, bit):
    stride = 1 << bit
    for start in range(0, len(state), 2*stride):
        for j in range(start, start+stride):
            a, b = state[j], state[j+stride]
            state[j], state[j+stride] = a+b, a-b


def adaptive_histories():
    """Measure a sign-dependent bit, then swap the order of the remaining two oracle calls."""
    n, base, _ = affine_chain(1)
    totals = Counter()
    for k in (5, 6, 7, 8):
        N = 1 << k
        snapshots = [[], []]
        final = [[0, 0], [0, 0]]
        for secret in range(N):
            _, rows = outlier_source(n, base, k, secret)
            access = PrintedPointAccess(rows, len(base), n, k)
            signs = [access.read(j) for j in range(k)]

            def read_sign(a, offset):
                return [-v if signs[(i+offset) % k] else v for i, v in enumerate(a)]

            initial = read_sign([1]*N, 0)
            hadamard_bit(initial, 0)
            for branch in (0, 1):
                start = [v if i % 2 == branch else 0 for i, v in enumerate(initial)]
                hadamard_bit(start, 0)
                for real in (0, 1):
                    state = start.copy()
                    if branch:
                        state = read_sign(state, 2)
                        hadamard_bit(state, 1)
                    if real:
                        access.mark(state)
                    else:
                        snapshots[branch].append(state.copy())
                    if not branch:
                        state = read_sign(state, 2)
                        hadamard_bit(state, 1)
                    hadamard_bit(state, 2)
                    final[real][0] += state[secret]**2
                    final[real][1] += sum(v*v for v in state)
        for branch, traces in enumerate(snapshots):
            degree = 1+branch
            for column in zip(*traces):
                frequencies = walsh(column)
                assert all(a == 0 for mask, a in enumerate(frequencies) if mask.bit_count() > degree)
                totals['null transcript Fourier columns'] += 1
            diagonal = sum(row[j]**2 for j, row in enumerate(traces))
            norm = sum(sum(v*v for v in row) for row in traces)
            assert diagonal <= F(volume(k, degree), N)*norm
        assert final[0][1] == final[1][1]
        h = F(volume(k, 2), N)
        assert F(*final[0]) <= h and F(*final[1]) <= optimal_hit(h, 1)
        totals['measured sign-dependent branches'] += 2*N
    return dict(totals)


def saturated_prints():
    n, base, _ = affine_chain(1)
    totals = Counter()
    for k, b in ((3, 0), (4, 0), (4, 3), (4, 4), (5, 2), (6, 1), (6, 2), (8, 1)):
        N = 1 << k
        circuit = TagInterrogation(k, b)
        plan = saturation_plan(circuit.hit, 12)
        assert optimal_hit(circuit.hit, plan.steps) == 1
        if plan.steps:
            assert optimal_hit(circuit.hit, plan.steps-1) < 1
        M = 2*len(plan.seed)
        matrix = [[plan.entry(i, j) for j in range(M)] for i in range(M)]
        c2 = plan.herald_probability()
        assert F(1, 4*M*M) <= c2 <= F(1, M*M)
        for i, u in enumerate(matrix):
            for j, v in enumerate(matrix):
                assert sum(a*b for a, b in zip(u, v)) == (i == j)*plan.denominator**2
                totals['rational gate Gram entries'] += 1
        for secret in sorted({0, 1, 3, 5, N//2, N-1}):
            _, rows = outlier_source(n, base, k, secret)
            access = PrintedPointAccess(rows, len(base), n, k)
            idle = circuit.amplitudes(access)
            active = idle.copy()
            for _ in range(plan.steps):
                access.mark(active)
                active = reflect_degree(active, b)
            idle_hat = [a*N**plan.steps for a in walsh(idle)]
            active_hat = walsh(active)
            aligned = []
            for freq in range(N):
                labels = [a*(idle_hat[freq] if j < plan.idle else active_hat[freq])
                          for j, a in enumerate(plan.seed)]
                if freq.bit_count() > b:
                    labels = plan.align(labels)
                aligned.append(labels)
            for column in zip(*aligned):
                values = walsh(column)
                assert all(v == 0 for j, v in enumerate(values) if j != secret)
                totals['decoded frequency-label amplitudes'] += N
            assert any(aligned[0]) and access.calls == b and access.point_calls == plan.steps
            totals['certain whole-tag readouts'] += 1
    return dict(totals)


def public_gate_rewinds():
    """Run every Hadamard, signed comparison and both projectors of the finite rational gate."""
    counter = Counter()
    for h in (F(1, 2), F(3, 4), F(3, 8)):
        plan = saturation_plan(h, 1)
        M, den = 2*len(plan.seed), plan.denominator
        R = 1 << (den-1).bit_length()
        dim = 2*M*M*R
        bits, ranks = M.bit_length()-1, R.bit_length()-1
        entries = [[plan.entry(i, j) for j in range(M)] for i in range(M)]
        rank_bits = list(range(2*bits, 2*bits+ranks))
        flag = dim//2

        def apply_w(state, inverse=False):
            before = list(range(bits, 2*bits))+rank_bits
            after = list(range(bits))+rank_bits
            if inverse:
                before, after = after, before
            temp = state.copy()
            for bit in before:
                hadamard_bit(temp, bit)
            middle = [0]*dim
            for addr, value in enumerate(temp):
                j, i, r = addr % M, (addr//M) % M, (addr//(M*M)) % R
                v = entries[i][j]
                keep = r < abs(v)
                dst = addr ^ (flag if keep else 0)
                middle[dst] = -value if keep and v < 0 else value
            for bit in after:
                hadamard_bit(middle, bit)
            return middle

        good = [flag+M*i for i in range(M)]
        for probe in ([1]*M, list(range(1, M+1)), [(-1)**j*(2*j+1) for j in range(M)]):
            target = [sum(a*b for a, b in zip(row, probe)) for row in entries]
            first = apply_w(probe+[0]*(dim-M))
            assert [first[i] for i in good] == target
            c2 = plan.herald_probability()
            assert F(sum(a*a for a in target), sum(a*a for a in first)) == c2
            stack = [(first, 0)]
            while stack:
                state, depth = stack.pop()
                for i in good:
                    state[i] = 0
                back = apply_w(state, True)
                for returned in (False, True):
                    branch = [v if (j < M) == returned else 0 for j, v in enumerate(back)]
                    forward = apply_w(branch)
                    image = [forward[i] for i in good]
                    chance = F(sum(v*v for v in image), sum(v*v for v in forward))
                    assert chance == (c2 if returned else 1-c2)
                    j = next(i for i, a in enumerate(target) if a)
                    assert all(a*target[j] == b*image[j] for a, b in zip(image, target))
                    counter['failed-herald recovery branches'] += 1
                    if depth < 2:
                        stack.append((forward, depth+1))
    return dict(counter)


def growing_guides():
    rng = Random(484985)
    n, base, _ = affine_chain(11)
    originals = [(84, n, base)]
    for size in (12, 24, 48, 96, 192):
        n, base = partition_source(size, Random(size))
        originals.append((n, n, base))
    quantiles = []
    for k, n, base in originals:
        code = AffineWitnesses(n, base)
        p = F(1, code.size+1)
        cuts, count = {}, 0
        for b in range(k+1):
            count += comb(k, b)
            for s in (0, 1, 2, 3, 7):
                if s not in cuts and optimal_hit(F(count, 1 << k), s) >= p:
                    cuts[s] = b
            if len(cuts) == 5:
                break
        quantiles.append((k, len(code.basis), *[cuts[s] for s in (0, 1, 2, 3, 7)]))
    assert quantiles[-1] == (671, 98, 191, 188, 187, 187, 185)
    large = []
    for t, d, logcost in ((175, 134, 121), (233, 178, 164), (689, 523, 508)):
        k = 4*t-1
        n, base, _ = affine_chain(d-1)
        code = AffineWitnesses(n, base)
        assert len(code.basis) == d
        secret = rng.getrandbits(k)
        sites, rows = outlier_source(n, base, k, secret)
        access = PrintedPointAccess(rows, len(base), n, k)
        assert access.basis_xor(secret, 0) == 1 and access.basis_xor(secret^1, 1) == 1
        assert not loss(access.clauses, code.uniform(rng))
        assert (sites, len(rows)) == (n+6*k, 22*k+6*d-5)
        p = F(1, code.size+1)
        e = (d+1)*p*p
        h = F(volume(k, t), 1 << k)
        classical = eight_hit(k, t)
        assert classical < p <= optimal_hit(h, 1) == h*(3-4*h)**2
        padded = sites+2
        registers = padded+1+9*comb(padded, 3)
        _, eta = registered_error(48*comb(registers+2, 3), 1)
        assert eta < F(1, 1 << 16)
        assert floor_log2((p-classical)/e) == floor_log2(((1-F(1, 1 << 15))*p-classical)/e) == logcost
        large.append((k, t, d, len(rows), logcost))
    return quantiles, large


if __name__ == "__main__":
    for check in (arithmetic, native_rotations, adaptive_histories, saturated_prints,
                  public_gate_rewinds, growing_guides):
        print(check.__name__, check(), flush=True)
