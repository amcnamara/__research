"""Keep a supplied vote mask with sharp worst-count probability while matching local slice laws."""

from bisect import bisect_right
from dataclasses import dataclass
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, product
from math import comb, lcm, prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native


def solve_gram(moments, degree):
    """Coefficients representing evaluation at distance zero in the moment inner product."""
    size = degree + 1
    rows = [[moments[i+j] for j in range(size)] + [F(i == 0)] for i in range(size)]
    for j in range(size):
        # Distances 0,...,degree have positive mass, so the Gram matrix is positive definite.
        rows[j] = [entry/rows[j][j] for entry in rows[j]]
        for i in range(size):
            if i != j:
                factor = rows[i][j]
                rows[i] = [x-factor*y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


@dataclass(frozen=True)
class SliceKernel:
    n: int
    shell_sizes: tuple
    shell_masses: tuple
    cumulative: tuple

    def atom_mass(self, seed, word):
        if seed.bit_count() != word.bit_count():
            return F(0)
        r = (seed ^ word).bit_count()//2
        return self.shell_masses[r]/self.shell_sizes[r]

    def draw(self, seed, rng):
        r = bisect_right(self.cumulative, rng.randrange(self.cumulative[-1]))
        if r == 0:
            return seed
        off = [i for i in range(self.n) if seed >> i & 1]
        on = [i for i in range(self.n) if not (seed >> i & 1)]
        for i in rng.sample(off, r) + rng.sample(on, r):
            seed ^= 1 << i
        return seed


@cache
def slice_kernel(n, k, t):
    if not (0 <= k <= n and 0 <= t and n >= 1):
        raise ValueError("invalid part size, mask weight or locality")
    m = min(k, n-k)
    degree = min(t, m)
    sizes = tuple(comb(k, r)*comb(n-k, r) for r in range(m+1))
    total = sum(sizes)
    moments = [F(sum(w*r**i for r, w in enumerate(sizes)), total) for i in range(2*degree+1)]
    coeff = solve_gram(moments, degree)
    diagonal = coeff[0]
    masses = []
    for r, size in enumerate(sizes):
        kernel = sum(c*r**i for i, c in enumerate(coeff))
        mass = F(size, total)*(1-kernel/diagonal) + F(r == 0)/diagonal
        masses.append(mass)
    assert min(masses) >= 0 and sum(masses) == 1
    denominator = lcm(*(p.denominator for p in masses))
    cumulative = tuple(accumulate(int(p*denominator) for p in masses))
    return SliceKernel(n, sizes, tuple(masses), cumulative)


def draw_local_masks(seeds, n, t, rng):
    """Three relative vote masks. Reads only the seed words and independent random bits."""
    if len(seeds) != 3 or n < 1 or t < 0 or any(y < 0 or y >= 1 << n for y in seeds):
        raise ValueError("expected three masks of the given width and nonnegative locality")
    return tuple(slice_kernel(n, y.bit_count(), t).draw(y, rng) for y in seeds)


def swap_kernel_checks():
    rng = Random(9271)
    site_tests = shells = triplets = 0
    for n in range(1, 9):
        for t in sorted(set((0, 1, 2, 3, n))):
            cap = comb(n, min(t, n//2))
            for k in range(n+1):
                seed = sum(1 << i for i in rng.sample(range(n), k))
                kernel = slice_kernel(n, k, t)
                hold = kernel.shell_masses[0]
                assert hold == F(1, comb(n, min(t, k, n-k))) and hold*cap >= 1
                # Inclusion probabilities through degree t determine every corresponding bit pattern.
                weights = {}
                for occupied in combinations(range(n), k):
                    word = sum(1 << i for i in occupied)
                    weights[word] = kernel.atom_mass(seed, word)
                assert sum(weights.values()) == 1 and weights[seed] == hold
                for width in range(min(t, n)+1):
                    for selected in combinations(range(n), width):
                        sites = sum(1 << i for i in selected)
                        got = sum(p for w, p in weights.items() if sites & w == sites)
                        assert got == F(comb(k, width), comb(n, width))
                        site_tests += 1
                for r, mass in enumerate(kernel.shell_masses):
                    if not mass:
                        continue
                    # Force the first ticket of this shell through the normal three-part entry.
                    class Ticket(Random):
                        def randrange(self, stop):
                            assert stop == kernel.cumulative[-1]
                            return kernel.cumulative[r-1] if r else 0
                    result = draw_local_masks((seed,)*3, n, t, Ticket(17))
                    assert all(w.bit_count() == k and (w ^ seed).bit_count() == 2*r for w in result)
                    shells += 1
            k = min(t, n//2)
            at_worst = slice_kernel(n, k, t)
            assert at_worst.shell_masses[0]**3 == F(1, cap**3)
            # At this count each atom is an intersection of at most t positive site tests.
            assert all(p == F(count, cap) for p, count in zip(at_worst.shell_masses, at_worst.shell_sizes))
            triplets += 1
    return site_tests, shells, triplets


def native_identity_check(decorated):
    # Two signed rows on parts of sizes two. Retain the entire native seed exactly
    # on a mask hold; otherwise assign all private names and the anchor zero.
    n = 2
    rows = ((1, -3, 5), (-2, 4, -6))
    center = 0b100110
    t = F(1, 1 << 256)
    _, _, blocks = print_native(rows, decorated)
    printed = literal_masks([clause for block in blocks for clause in block])
    raw, at_zero = {}, {}
    kernel = {}
    for mask in range(1 << (3*n)):
        x = mask ^ center
        bits = [tuple(((x >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in rows]
        raw[mask] = 2**(1+len(rows))*prod(clause_weight(b, t, decorated) for b in bits)
        at_zero[mask] = t**loss(printed, x)
        assert 0 < at_zero[mask] < raw[mask]
        parts = tuple((mask >> (n*i)) & 3 for i in range(3))
        choices = []
        for seed in parts:
            s = slice_kernel(n, seed.bit_count(), 1)
            choices.append([(y, s.atom_mass(seed, y)) for y in range(4) if y.bit_count() == seed.bit_count()])
        kernel[mask] = {sum(y << (n*i) for i, (y, _) in enumerate(out)): prod(p for _, p in out)
                        for out in product(*choices)}
        assert sum(kernel[mask].values()) == 1
    total = sum(raw.values())
    incoming = dict.fromkeys(raw, F(0))
    for x, row in kernel.items():
        for y, prob in row.items():
            if y != x:
                incoming[y] += raw[x]*prob
    moment = 0
    normalizer = 0
    for x in raw:
        hold = kernel[x][x]
        assert hold >= F(1, comb(n, 1)**3)
        zero_q = hold*at_zero[x] + incoming[x]
        # Each remaining microscopic word received exactly its true mass times hold.
        normalizer += zero_q + hold*(raw[x]-at_zero[x])
        moment += at_zero[x]**2/zero_q + (raw[x]-at_zero[x])/hold
    assert normalizer == total and 1 < moment/total <= comb(n, 1)**3
    return len(raw), sum(map(len, kernel.values()))


if __name__ == "__main__":
    print("Exact local inclusion tests, forced shells, sharp three-part bounds:", swap_kernel_checks())
    native = [native_identity_check(flag) for flag in (False, True)]
    print("Native raw weights and mask transitions, both printers:", tuple(map(sum, zip(*native))))
