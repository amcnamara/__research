"""Exact controls for interference conditioned on the full proper-clause report."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb


def bad_row(sites, bits):
    mask = sum(1 << i for i in sites)
    forbidden = sum(b << i for i, b in zip(sites, bits))
    return mask, forbidden


def padded_binary(sites, bits, pad):
    return [bad_row((*sites, pad), (*bits, b)) for b in range(2)]


def report(word, rows):
    return sum(1 << i for i, (mask, corner) in enumerate(rows)
               if word & mask == corner)


def private_block(a, first):
    guards = (first, first + 3)
    rows = [bad_row((a, *guards), (b, r, s))
            for b, r, s in product(range(2), repeat=3) if (r, s) != (b, 1-b)]
    for r in guards:
        rows.extend(bad_row((r, r + 1, r + 2), (1, b, b)) for b in range(2))
    return rows


def walsh(values):
    values = list(values)
    step = 1
    while step < len(values):
        for base in range(0, len(values), 2 * step):
            for i in range(base, base + step):
                a, b = values[i], values[i + step]
                values[i], values[i + step] = a + b, a - b
        step *= 2
    return values


def doubled_post_h_projection(index, r):
    """Sparse column of twice the transformed single-guard projector."""
    if (index >> (r + 1)) & 3:
        return [(index, 1), (index ^ (1 << r), -1)]
    return [(index, 2)]


def check_local_spectrum():
    rows = private_block(0, 1)
    spectra = []
    for old in (0, 1):
        accepted = {word for word in range(old, 128, 2) if not report(word, rows)}
        diagonal = Counter()
        for word in accepted:
            column = Counter()
            for middle, s in doubled_post_h_projection(word, 1):
                for other, t in doubled_post_h_projection(middle, 4):
                    if other in accepted:
                        column[other] += s * t
            assert set(column) == {word}
            diagonal[Fraction(column[word], 4)] += 1
        assert diagonal == {Fraction(1, 2): 2, Fraction(1, 4): 6}
        spectra.append(diagonal)
    return spectra


def private_exception(vector, guards):
    """Sixteen times I minus sixteen times the pre-H two-guard projector."""
    result = vector
    for r in guards:
        prev = result
        result = [4 * val if (index >> r) & 1 else
                  sum(prev[index ^ (flip << (r + 1))] for flip in range(4))
                  for index, val in enumerate(prev)]
    return [16 * val - proj for val, proj in zip(vector, result)]


def check_full_measurements():
    old = [bad_row((0, 1, 2), (0, 0, 0)), bad_row((0, 1, 2), (1, 1, 1))]
    blocks = [private_block(0, 3), private_block(1, 9)]
    rows = old + blocks[0] + blocks[1]
    labels = [report(w, rows) for w in range(1 << 15)]
    for x in range(8):
        assert min(v.bit_count() for v in labels[x::8]) == report(x, old).bit_count()
    # Raw reports control both the complex phase and which words survive the filter.
    tails = []
    for selector in range(4):
        amp = [((v % 7 - 3) + 1j * ((v // 17) % 5 - 2))
               if (v + selector).bit_count() % (selector + 2) else 0 for v in labels]
        assert any(amp)
        transformed = walsh(amp)
        dist = Counter()
        for v, z in zip(labels, transformed):
            good = int(not ((v >> 2) & 1023)) + int(not (v >> 12))
            # Integer real/imaginary parts remain far below the exact 53-bit limit.
            dist[good] += int(z.real)**2 + int(z.imag)**2
        total = sum(dist.values())
        assert total == len(amp) * sum(int(z.real)**2 + int(z.imag)**2 for z in amp)
        for g in (1, 2):
            assert 4 * sum(dist[i] for i in range(g, 3)) <= total * sum(
                comb(2, j) for j in range(g, 3))
        tails.append(Fraction(dist[2], total))

    # The same residual multiplier is applied after a coherent sum of interventions.
    amp = [1 + (v % 5) for v in labels]
    phase0 = [1 - 2 * ((x >> 4) & 1) for x in range(len(amp))]
    phase1 = [1 - 2 * ((x >> 14) & 1) for x in range(len(amp))]
    blocked = [(p + q) * a * (1 + (v % 3))
               for p, q, a, v in zip(phase0, phase1, amp, labels)]
    g0, g1 = (3, 6), (9, 12)
    assert not any(private_exception(amp, g0)) and not any(private_exception(amp, g1))
    assert any(private_exception(blocked, g0)) and any(private_exception(blocked, g1))
    assert not any(private_exception(private_exception(blocked, g0), g1))
    two = [p * q * a for p, q, a in zip(phase0, phase1, amp)]
    assert any(private_exception(private_exception(two, g0), g1))
    return len(labels), tails


def check_copy_path():
    # Four copies and a dedicated padding bit for each oriented mismatch.
    rows = []
    for i in range(3):
        for b in (0, 1):
            rows += padded_binary((i, i+1), (b, 1-b), 4 + 2*i+b)
    flags = defaultdict(lambda: [set(), set()])
    for w in range(1 << 10):
        flags[report(w, rows)][w & 1].add(w & 15)
    both = {v: z for v, z in flags.items() if all(z)}
    assert both == {0: [{0}, {15}]}
    return len(flags)


def split_guard_source(corners):
    # The shared-flag control enumerates every one of the 256 old three-bit
    # formulas. The separate copy-path test checks the bounded-degree replacement.
    guards = []
    zsites = [1, 2, 3]
    for k, corner in enumerate(corners):
        t = 4+k
        zsites.append(t)
        bits = [(corner >> j) & 1 for j in range(3)]
        guards += [bad_row((0, 1, t), (1, bits[0], 0)),
                   bad_row((t, 2, 3), (1, bits[1], bits[2]))]
    pad = 4 + len(corners)
    pins = [row for z in zsites for row in padded_binary((0, z), (0, 1), pad)]
    return pad+1, guards + pins


def check_printed_phase_decoder():
    # One old clause x0 OR x1 OR x2. Six flags occupy 0..5, three old sites
    # and the split bit 6..9. Each padded binary has a separate pad above them.
    edges, pins = [], []
    padding = 10
    for i in range(5):
        for b in (0, 1):
            edges += padded_binary((i, i + 1), (b, 1-b), padding)
            padding += 1
    for i in range(4):
        pins += padded_binary((i + 2, i + 6), (0, 1), padding)
        padding += 1
    guards = [bad_row((1, 6, 9), (1, 0, 0)), bad_row((9, 7, 8), (1, 0, 0))]
    errors = []
    for pads in (0, (1 << 14) - 1, 4037):
        wrong = 0
        for base in range(1024):
            word = base | (pads << 10)
            raw_edges = report(word, edges)
            raw_pins, raw_guards = report(word, pins), report(word, guards)
            if raw_edges:
                failed_edges = [((raw_edges >> (4*i)) & 15) for i in range(5)]
                i = next(i for i, pattern in enumerate(failed_edges) if pattern)
                root = int(failed_edges[i] >= 4) ^ (sum(map(bool, failed_edges[:i])) & 1)
            else:
                root = int(not raw_pins and bool(raw_guards))
            disagree = root != (word & 1)
            assert disagree == (word & 63 == 63 and not raw_guards)
            wrong += disagree
        assert wrong <= 1024 >> 6
        errors.append(wrong)
    assert errors == [errors[0]] * 3
    return errors[0], Fraction(1024 - 2*errors[0], 1024)**2


def check_exact_filter():
    formulas = 0
    tested = 0
    maxima = []
    for mask in range(256):
        corners = [i for i in range(8) if (mask >> i) & 1]
        n, rows = split_guard_source(corners)
        fibers = defaultdict(lambda: [0, 0])
        assert report(0, rows) == 0
        for w in range(1 << n):
            fibers[report(w, rows)][w & 1] += 1
        collisions = [s for s, counts in fibers.items() if all(counts)]
        assert collisions == ([] if mask == 255 else [0])
        # All other fibers have a determined sign. The loss in the normalized
        # squared projection formula is exactly 4*a*b/(a+b) divided by 2^n.
        a, b = fibers[0]
        loss = Fraction(4*a*b, (a+b)*(1 << n))
        assert (loss == 0) == (mask == 255)
        if len(corners) in (1, 7, 8):
            maxima.append(1-loss)
        if mask in (0, 1, 254, 255):
            direct = sum(Fraction((c-d)**2, c+d) for c, d in fibers.values()) / (1 << n)
            assert direct == 1-loss
        formulas += 1
        tested += 1 << n
    return formulas, tested, min(maxima), max(maxima)


if __name__ == "__main__":
    print("compressed valid-block spectra", check_local_spectrum())
    words, tails = check_full_measurements()
    print("two attached blocks, physical words", words, "four exact Fourier success masses", tails)
    print("four-copy proper path reports", check_copy_path())
    print("resolved six-flag phase errors per 1024 and exact full-word mass",
          check_printed_phase_decoder())
    print("split-guard formulas, physical words and sampled reachability range", check_exact_filter())
