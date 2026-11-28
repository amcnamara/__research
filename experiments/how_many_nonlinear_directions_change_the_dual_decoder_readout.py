"""Exact Fourier sampling, projected atoms, Fano charges and paired-forest sections."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import log2
from random import Random

from dual_channel_decoding_for_an_affine_bank_of_ors import block_weight, span, walsh
from finding_boundary_periods_by_doubling_native_spin_regions import fano, passing
from isolated_words_from_private_linear_fibers import apply, basis, combine, kernel, transpose
from joining_affine_boundary_relations_in_the_rank_three_verifier import linear_solver, normal


def joint_sample_test(rng):
    sectors = changed = 0
    for m in (2, 3, 4):
        n = 2*m
        for _ in range(8):
            rank = min(m, 3)
            while len(h := basis(rng.randrange(1 << n) for _ in range(rank))) != rank:
                pass
            solve = linear_solver(h, n)
            left = [solve(1 << i) for i in range(rank)]
            q = kernel(h, n)[:2]
            table = [rng.randrange(1 << rank) for _ in range(1 << len(q))]
            decode = [apply(left, y) ^ table[apply(q, y)] for y in range(1 << n)]
            for s, delta in enumerate(span(h)):
                assert all(decode[y ^ delta] == decode[y] ^ s for y in range(1 << n))
            amp = [(-1)**block_weight(e, m)*3**(m-block_weight(e, m)) for e in range(1 << n)]
            for rho in range(1 << rank):
                true = walsh([a*(-1)**((rho & decode[i]).bit_count() % 2) for i, a in enumerate(amp)])
                kernel_num = walsh([(-1)**((rho & v).bit_count() % 2) for v in table])
                old_mass = Counter()
                new_mass = Counter()
                for x, observed in enumerate(true):
                    # x determines the input target b=Hx in this joint-amplitude formula.
                    z = x ^ combine(left, rho)
                    t = sum(c for v, c in enumerate(kernel_num) if block_weight(z ^ combine(q, v), m) == m)
                    assert observed*(1 << len(q)) == (4**m)*t
                    key = apply(h, x), normal(x, basis(q))
                    old_mass[key] += (4**m)**2 * (block_weight(z, m) == m)
                    new_mass[key] += observed**2
                    changed += observed**2 != (4**m)**2 * (block_weight(z, m) == m)
                assert old_mass == new_mass
                sectors += len(new_mass)
    assert changed
    return sectors, changed


def atoms(rng):
    for m in range(1, 7):
        words = [sum(v << (2*i) for i, v in enumerate(values)) for values in product((1, 2, 3), repeat=m)]
        for _ in range(24):
            tests = basis(rng.randrange(4**m) for _ in range(rng.randrange(1, 2*m+1)))
            counts = Counter(apply(tests, z) for z in words)
            assert Fraction(max(counts.values()), len(words)) <= Fraction(2, 3)**len(tests)
    _, rows, n = fano(False)
    for w in range(1 << n):
        loss = sum(not passing(w, row) for row in rows)
        assert loss >= ((w ^ (w >> 1)) & 1)
    entropy = -(log2(1/16)/16 + 15*log2(15/16)/16)
    assert (2/3)*log2(3/2)-entropy > 0.05


def best_section(scopes):
    cols = [((1 << a) | (1 << c)) for row in scopes for a, c in ((row[0], row[2]), (row[1], row[2]))]
    m = len(scopes)
    chosen = []
    for mask in range(1 << m):
        if mask.bit_count()*2 <= len(chosen):
            continue
        edges = [2*i+j for i in range(m) if mask >> i & 1 for j in (0, 1)]
        if len(basis(cols[e] for e in edges)) == len(edges):
            chosen = edges
    nu = len(chosen)//2
    for i, col in enumerate(cols):
        if len(basis([*(cols[j] for j in chosen), col])) > len(chosen):
            chosen.append(i)
    n = max(max(t) for t in scopes)+1
    solve = linear_solver(transpose([cols[j] for j in chosen], n), len(chosen))
    labels = []
    fixed = 0
    for i in range(m):
        for p in (1, 2, 3):
            mask = p << (2*i)
            selected = solve(combine(cols, mask))
            section = sum(1 << v for j, v in enumerate(chosen) if selected >> j & 1)
            assert combine(cols, section) == combine(cols, mask)
            fixed += section == mask
            labels.append((mask, section))
    assert fixed == len(chosen)+nu
    return labels, cols, nu


def mean_control(rng):
    cycle = [(i, (i+1)%4, i+4) for i in range(4)]
    fano_lines = sorted({tuple(sorted((a, b, a ^ b))) for a in range(1, 8) for b in range(a+1, 8)})
    checks = 0
    for scopes, girth in [(cycle, 8), (fano_lines, 6), (list(combinations(range(4), 3)), 4)]:
        m = len(scopes)
        labels, cols, nu = best_section(scopes)
        for _ in range(8):
            sign = rng.randrange(4**m)
            signed = [((-1)**(((mask ^ section) & sign).bit_count() % 2), section)
                      for mask, section in labels]
            def mean(prefix):
                total = Fraction(m, 4)
                for coeff, section in signed:
                    val = Fraction(coeff, 4)
                    for i in range(m):
                        p = (section >> (2*i)) & 3
                        if p:
                            val *= ((-1)**((prefix[i] & p).bit_count() % 2)
                                    if i < len(prefix) else Fraction(-1, 3))
                    total += val
                return total
            value = mean([])
            expected = Fraction(m, 4) - Fraction(len(basis(cols))+nu, 12)
            assert abs(value-expected) <= Fraction(3*m, 4*3**(girth//2-1))
            word = []
            for i in range(m):
                word.append(min((1, 2, 3), key=lambda z: mean(word+[z])))
            loss = mean(word)
            assert loss.denominator == 1 and 0 <= loss <= value
            z = sum(p << (2*i) for i, p in enumerate(word))
            coordinates = [section for mask, section in labels if mask.bit_count() == 1]
            corrected = apply(coordinates, z ^ sign) ^ sign
            native = linear_solver(cols, max(max(t) for t in scopes)+1)(corrected ^ sign)
            assert native is not None and loss == m-block_weight(corrected, m)
            checks += 1
    return checks


def slack_control():
    # For an explicit nonlinear bank, evaluate every prefix by the factored formula
    # independently of the squared amplitudes of its full output distribution.
    m, h, b = 2, [0b1011], 1
    left = [1]
    q = kernel(h, 2*m)[:2]
    g = [0, 0, 0, 1]
    shifts = span(q)
    size = len(shifts)
    def affine(z):
        rho = b ^ apply(h, z)
        return rho, z ^ combine(left, rho)
    weights = {}
    for z in range(4**m):
        rho, x = affine(z)
        coeff = walsh([(-1)**((rho & v).bit_count() % 2) for v in g])
        num = sum(c for c, u in zip(coeff, shifts) if block_weight(z ^ u, m) == m)
        weights[z] = num*num, m-block_weight(x, m)
    norm = sum(v for v, _ in weights.values())
    mean = Fraction(sum(v*loss for v, loss in weights.values()), norm)
    threshold = int(mean)+1

    def factored(prefix, width):
        total = 0
        # 4*(T-V) = 4T-m - sum of the three one-block characters per block.
        chars = [(0, 4*threshold-m)] + [(u << (2*i), -1) for i in range(m) for u in (1, 2, 3)]
        for ui, u in enumerate(shifts):
            for vi, v in enumerate(shifts):
                for a, ga in enumerate(g):
                    for c, gc in enumerate(g):
                        label = ga ^ gc
                        ksign = (-1)**(((a & ui).bit_count()+(c & vi).bit_count()) % 2)
                        for mask, amplitude in chars:
                            def sign(z):
                                rho, x = affine(z)
                                return (-1)**(((rho & label).bit_count()+(x & mask).bit_count()) % 2)
                            zero_sign = sign(0)
                            term = ksign*amplitude*zero_sign
                            for i in range(m):
                                block_mask = 3 << (2*i)
                                pins = ((1 << width)-1) & block_mask
                                entries = [y << (2*i) for y in range(4)]
                                term *= sum(sign(y)*zero_sign for y in entries
                                            if ((y ^ prefix) & pins) == 0 and
                                            ((y ^ u) & block_mask) and ((y ^ v) & block_mask))
                            total += term
        return Fraction(total, 4)
    for width in range(2*m+1):
        for prefix in range(1 << width):
            direct = sum(w*(threshold-loss) for z, (w, loss) in weights.items()
                         if z % (1 << width) == prefix)
            assert direct == factored(prefix, width)
    word = 0
    for i in range(2*m):
        if factored(word, i+1) <= 0:
            word |= 1 << i
    assert weights[word][0] > 0 and weights[word][1] <= mean


def main():
    rng = Random(419031)
    sectors, changed = joint_sample_test(rng)
    atoms(rng)
    scores = mean_control(rng)
    slack_control()
    print(f'{sectors} joint Fourier sectors preserved; {changed} individual output weights changed.')
    print('144 block-projection atom bounds, all 128 Fano port charges and the padded entropy exponent.')
    print('All 31 nonlinear conditional slack sums agree with the exact Born law.')
    print(f'{scores} signed paired-forest sections, exact means and verified deterministic native words.')


if __name__ == '__main__':
    main()
