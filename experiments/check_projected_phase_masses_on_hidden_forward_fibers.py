"""Check forward-fiber truncation, arbitrary projection rows and a tagged collision."""
from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_two_phase_sat_amplitudes_by_conditional_rows import full_gate_amplitudes, row_coefficients, soft
from estimating_fourier_agreement_from_paired_signed_star_queries import combine
from quantum_source_fingerprint import character, fwht


def image(word, rows):
    return sum(((word & row).bit_count() % 2) << i for i, row in enumerate(rows))


def grouped(values, rows):
    masses = Counter()
    for a, amplitude in enumerate(values):
        masses[image(a, rows)] += amplitude ** 2
    return masses


def check_rows(p, gamma, second, rows, limit, cutoff):
    size = len(p)
    g = [[gamma[y] * character(p[y], x) for x in range(size)] for y in range(size)]
    gate = full_gate_amplitudes(g, second)
    d = row_coefficients(second)
    counts = Counter(p)
    large = Fraction(sum(n for n in counts.values() if n > limit), size)
    prefixes = 0
    for b in range(size):
        original = [0] * size
        truncated = [0] * size
        hits = 0
        for y, u in enumerate(p):
            val = d[u][y ^ b]
            original[u] += gamma[y] * val
            truncated[u] += gamma[y] * soft(val, cutoff)
            hits += abs(val) > cutoff
        assert sum((x-y)**2 for x, y in zip(original, truncated)) <= size*(large+limit*cutoff**2)
        assert sum(w*w for w in truncated) <= hits
        full = [Fraction(v, size) for v in fwht(original)]
        after = [Fraction(v, size) for v in fwht(truncated)]
        assert full == [gate[a, b] for a in range(size)]
        bad_errors = [original[u]-truncated[u] if counts[u]>limit else 0 for u in range(size)]
        bad_spectrum = [Fraction(x,size) for x in fwht(bad_errors)]
        for j in range(len(rows)+1):
            labels = grouped(after, rows[:j])
            group = {combine(rows[:j], k) for k in range(1<<j)}
            maximum = max(sum(counts[u^h]>limit for h in group) for u in range(size))
            cap = Fraction(maximum,len(group))*sum(e*e for e in bad_errors)/size
            assert all(v<=cap for v in grouped(bad_spectrum,rows[:j]).values())
            for z in range(1 << j):
                signed = sum(character(z, k)*truncated[u]*truncated[u ^ combine(rows[:j], k)]
                             for k in range(1 << j) for u in range(size))
                assert Fraction(signed, size << j) == labels[z]
                prefixes += 1
    return size*size, prefixes


def finite_laws():
    rng = Random(559781)
    families = amplitudes = prefixes = 0
    def apply(p, g, d, rows, limit, beta):
        nonlocal families, amplitudes, prefixes
        a, k = check_rows(p, g, d, rows, limit, beta)
        families += 1
        amplitudes += a
        prefixes += k
    for p, gamma, bits in product(product(range(2), repeat=2), product((-1, 1), repeat=2), range(16)):
        second = [[1-2*((bits >> (2*u+v)) & 1) for v in range(2)] for u in range(2)]
        apply(p, gamma, second, (1, 1), 1, Fraction(1, 4))
    for width, repetitions in ((2, 28), (3, 20), (4, 12)):
        n = 1 << width
        for _ in range(repetitions):
            p = [rng.randrange(n) if u % 3 else 0 for u in range(n)]
            gamma = [rng.choice((-1, 1)) for _ in range(n)]
            d = [[rng.choice((-1, 1)) for _ in range(n)] for _ in range(n)]
            rows = [rng.randrange(n) for _ in range(3)]
            apply(p, gamma, d, rows, rng.randrange(1, n), Fraction(rng.randrange(1, 8), 8))
    print("forward laws, original amplitudes, dependent or independent prefix masses",
          families, amplitudes, prefixes)


def tagged_obstructions():
    cases = atoms = 0
    for body, tags in ((2, 1), (2, 2), (4, 1)):
        inner = 1 << body
        size = inner << tags
        # Any shifted bent filter realizes the tagged law. Exercise every center.
        def bent(z):
            return -1 if ((z & (z >> 1) & 0x55).bit_count() % 2) else 1
        dual = fwht(bent(z) for z in range(inner))
        assert all(abs(x) == 1 << (body//2) for x in dual)
        for shift in range(inner):
            g = [[bent(y ^ shift) if y < inner else character(x, y) for x in range(size)]
                 for y in range(size)]
            d = [[dual[v % inner] // (1 << (body//2)) if not u else 1 for v in range(size)]
                 for u in range(size)]
            out = full_gate_amplitudes(g, d)
            for (a, b), val in out.items():
                want = (Fraction(inner, size**2) if b == shift else
                        Fraction(1, size**2) if b >= inner else 0)
                assert val**2 == want
            cases += 1
            atoms += len(out)
    print("tagged two-phase shifts, full atoms with exact mass", cases, atoms)


if __name__ == "__main__":
    finite_laws()
    tagged_obstructions()
