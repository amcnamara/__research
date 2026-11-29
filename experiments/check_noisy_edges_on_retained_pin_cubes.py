"""Exact aggregate-error, low-degree weighted-atom and true native endpoint controls."""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from check_quantum_outcomes_between_certified_residual_cubes import accumulated_queries
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from named_bit_refutations_with_shared_residual_cubes import overlap_price
from zero_loss_moments_on_the_printed_five_row_source import degree_four_table, lift_word, petersen_blocks


def noisy_weights(x, y):
    return (Fraction((x+7*y)**2, 100), Fraction((7*x-y)**2, 100))


def noisy_path():
    stats = Counter()
    for x, y in product((-1, 1), repeat=2):
        weights = noisy_weights(x, y)
        assert sum(weights) == 1
        assert weights[int(x == y)] == Fraction(9, 25)
        assert min(weights) > 0
    for length in (1, 2, 4):
        rows, u, v, a, b, s = accumulated_queries(length, False)
        for i in range(length):
            masks = literal_masks(rows[12*i:12*i+12])
            names = (a[i], b[i], s[i], u[i], v[i], u[i+1], v[i+1])
            for vals in product(range(2), repeat=7):
                word = sum(bit << (j-1) for j, bit in zip(names, vals))
                if vals[3] != vals[4] or loss(masks, word):
                    continue
                weights = noisy_weights((-1)**vals[0], (-1)**vals[1])
                mistakes = [sum(z != (vals[3] ^ e) for z in vals[5:]) for e in (0, 1)]
                assert sum(w*n for w, n in zip(weights, mistakes)) == Fraction(18, 25)
                assert sum(w for w, n in zip(weights, mistakes) if n == 0) == Fraction(16, 25)
                stats["valid two-pin outcome checks"] += 2
        # A fixed globally consistent transcript is exponentially unlikely even when it exists.
        assert sum(Fraction(16, 25)**(length-sum(bits))*Fraction(9, 25)**sum(bits)
                   for bits in product(range(2), repeat=length)) == 1
    return stats


def sharp_error_threshold():
    stats = Counter()
    rows = [tuple(-j if x & (1 << (j-1)) else j for j in (1, 2, 3))
            for x in range(8) if x.bit_count() != 1]
    masks = literal_masks(rows)
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        native = literal_masks([r for group in blocks for r in group])
        for word in range(8):
            raw = loss(masks, word)
            assert raw == (word.bit_count() != 1)
            full = lift_word(rows, word, decorated, 0, False)
            assert loss(native, full) == raw
            if not raw:
                assert word.bit_count() == 1
                stats["satisfying words at error one"] += 1
            stats["exactly-one native clauses"] += len(native)
    # Degree-four nonglobal controls: weighted marginal on a fresh sign from an actual parity row.
    scopes = petersen_blocks()
    phases = [-1]+[1]*9
    moments, _ = degree_four_table(scopes, phases)
    for (a, b, c), sigma in zip(scopes, phases):
        x, y, z = [1 << (v-1) for v in (a, b, c)]
        for coefficients in ((1, 7), (7, -1)):
            u, v = coefficients
            weight = Fraction(u*u+v*v+2*u*v*moments.get(x ^ y, 0), 100)
            actual = []
            for bit in (1, -1):
                p = Fraction((u*u+v*v)*(1+bit*moments.get(z, 0))
                             +2*u*v*(moments.get(x ^ y, 0)+bit*moments.get(x ^ y ^ z, 0)), 200)
                actual.append(p)
            assert sum(actual) == weight and sorted(actual) == [Fraction(9, 50), Fraction(8, 25)]
            assert actual[(sigma < 0) ^ (coefficients[1] < 0)] == Fraction(8, 25)
            stats["nonglobal weighted atoms"] += 2
    return stats


def degree_prices():
    stats = Counter()
    for k in range(8, 46):
        for d in range(3, k, 2):
            for a in range(2, k, 3):
                g = a-1
                m = k-max(a, d, g)
                if m < 2:
                    continue
                t = m//2
                h = 1+(m-t)//2
                assert t+h-1+max(a, d) <= k and t+2*(h-1)+g <= k
                assert 8*t*h >= m*m-1
                assert overlap_price(k*2, h, t, Fraction(3, 4)) <= (1-Fraction(h, 8*k))**t
                stats["joint-degree restriction envelopes"] += 1
    rng = Random(703)
    for n in (4, 5, 6):
        for _ in range(80):
            bits = list(range(n))
            rng.shuffle(bits)
            cube = rng.randrange(1 << n)
            law = [rng.randrange(1, 8) if word != cube else 0 for word in range(1 << n)]
            for x, w in enumerate(law):
                if not w:
                    continue
                weights = noisy_weights((-1)**(x & 1), (-1)**((x >> 1) & 1))
                for p in weights:
                    mass = p*w
                    charge = sum(mass for site in bits if (x ^ cube) & (1 << site))
                    assert mass <= charge
                    stats["weighted union inequalities"] += 1
    return stats


if __name__ == "__main__":
    print("Actual noisy quantum branch", noisy_path(), flush=True)
    print("Strict error-one endpoint and nonglobal atoms", sharp_error_threshold(), flush=True)
    print("Aggregate degree and probability accounting", degree_prices(), flush=True)
