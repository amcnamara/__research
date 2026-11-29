"""Sharp three-site transport, translate probabilities, and native retention on balanced masks."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, lcm, prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native


@cache
def balanced_shells(n):
    """Return overlap values, shell sizes, and exact probabilities on the distance shells."""
    if n < 2 or n % 2:
        raise ValueError("the part must have positive even size")
    k = n//2
    u = tuple(1-F(4*j, n) for j in range(k+1))
    sizes = tuple(comb(k, j)**2 for j in range(k+1))
    tau = min(map(abs, u))
    assert tau == (F(2, n) if n % 4 else 0)
    c = F(1) if n == 2 else (F(1, n-1)-tau**2)/(1-tau**2)
    middle_count = sum(abs(v) == tau for v in u)
    mass = tuple(c/2 if abs(v) == 1 else
                 (1-c)/middle_count if abs(v) == tau else F(0) for v in u)
    assert min(mass) >= 0 and sum(mass) == 1
    return u, sizes, mass, tau, c


def draw_balanced(n, seed, rng):
    if seed < 0 or seed >= 1 << n or seed.bit_count() != n//2:
        raise ValueError("the seed must lie on the balanced slice")
    _, _, mass, _, _ = balanced_shells(n)
    total = lcm(*(p.denominator for p in mass))
    ticket = rng.randrange(total)
    j = 0
    while ticket >= int(mass[j]*total):
        ticket -= int(mass[j]*total)
        j += 1
    ones = [i for i in range(n) if seed >> i & 1]
    zeros = [i for i in range(n) if not (seed >> i & 1)]
    return seed ^ sum(1 << i for i in rng.sample(ones, j)+rng.sample(zeros, j))


def shell_and_view_checks(n):
    u, sizes, mass, _, _ = balanced_shells(n)
    total = comb(n, n//2)
    for degree in range(4):
        assert sum(w*v**degree for w, v in zip(mass, u)) == sum(
            F(m, total)*v**degree for m, v in zip(sizes, u))
    rng = Random(1187+n)
    seed = sum(1 << i for i in rng.sample(range(n), n//2))
    # A signed observation of the raw output XORs both the original vote and a literal sign.
    signed_offset = rng.randrange(1 << n) ^ rng.randrange(1 << n)
    atoms = [m for m in range(1 << n) if m.bit_count() == n//2]
    denom = lcm(*((p/count).denominator for p, count in zip(mass, sizes)))
    weights = [int(denom*mass[(x ^ seed).bit_count()//2]/sizes[(x ^ seed).bit_count()//2])
               for x in atoms]
    assert sum(weights) == denom
    tests = 0
    for degree in range(min(3, n)+1):
        for sites in combinations(range(n), degree):
            selected = sum(1 << i for i in sites)
            seen = Counter()
            for word, weight in zip(atoms, weights):
                seen[(word ^ signed_offset) & selected] += weight
            for values in product((0, 1), repeat=degree):
                bits = sum(b << i for b, i in zip(values, sites))
                remaining = n//2 - ((bits ^ signed_offset) & selected).bit_count()
                ways = comb(n-degree, remaining) if 0 <= remaining <= n-degree else 0
                assert seen[bits]*total == denom*ways
                tests += 1
    # Exercise each positive shell via an exact integer ticket.
    tickets = lcm(*(p.denominator for p in mass))
    cumulative = 0
    shells = 0
    for j, p in enumerate(mass):
        if p:
            class FirstTicket(Random):
                def randrange(self, stop):
                    assert stop == tickets
                    return cumulative
            word = draw_balanced(n, seed, FirstTicket(702+n+j))
            assert word.bit_count() == n//2 and (word ^ seed).bit_count() == 2*j
            shells += 1
        cumulative += int(p*tickets)
    return tests, shells


def translate_majorants(n):
    u, sizes, mass, tau, c = balanced_shells(n)
    uniform = [F(s, sum(sizes)) for s in sizes]
    expected = [F(0)]*3
    probabilities = [F(0)]*3
    for js in product(range(len(u)), repeat=3):
        vs = [u[j] for j in js]
        overlap = prod(vs)
        l = [F(1) if n == 2 else (v*v-tau*tau)/(1-tau*tau) for v in vs]
        assert min(l) >= 0
        any_translate = all(abs(v) == 1 for v in vs)
        events = (any_translate, any_translate and overlap == 1, all(v == 1 for v in vs))
        bounds = (prod(l), prod(l)*(1+overlap)/2, prod(h*(1+v)/2 for h, v in zip(l, vs)))
        for i, (event, bound) in enumerate(zip(events, bounds)):
            assert bound >= int(event)
            expected[i] += prod(uniform[j] for j in js)*bound
            probabilities[i] += prod(mass[j] for j in js)*int(event)
    assert probabilities == expected == [c**3, c**3/2, (c/2)**3]
    assert 1/probabilities[-1] == (2/c)**3
    return len(u)**3


def native_retention(n, decorated):
    """One native signed junction with three named endpoints in larger balanced parts."""
    # The remaining balanced-mask sites enter no junction; all native private bits are kept on a hold.
    row = (n, -2*n, 3*n)
    _, _, blocks = print_native((row,), decorated)
    native = literal_masks(blocks[0])
    t = F(1, 2**256)
    _, sizes, mass, _, c = balanced_shells(n)
    hold = (c/2)**3
    center = (1, 0, 1)
    raw, private_zero = {}, {}
    for mask_bits in product((0, 1), repeat=3):
        word = tuple(a ^ b for a, b in zip(center, mask_bits))
        truth = tuple(x ^ (lit < 0) for x, lit in zip(word, row))
        # The print has a common anchor and one padding spin.
        raw[mask_bits] = 4*clause_weight(truth, t, decorated)
        raw_word = sum(v << (abs(lit)-1) for v, lit in zip(word, row))
        private_zero[mask_bits] = t**loss(native, raw_word)
        assert 0 < private_zero[mask_bits] < raw[mask_bits]

    # The shell kernel is symmetric. For each fixed output and either bit of its endpoint,
    # the incoming kernel mass from seeds with endpoint one is one half.
    for output_bit in (0, 1):
        incoming = sum(p*F(n//2-j if output_bit else j, n//2) for j, p in enumerate(mass))
        assert incoming == F(1, 2)
    mean = sum(raw.values())/8
    normalizer = moment = 0
    for bits, weight in raw.items():
        moved_to_word = mean-hold*weight
        assert moved_to_word >= 0
        zero = private_zero[bits]
        q_zero = hold*zero + moved_to_word
        # On an off-diagonal move, use the all-zero private completion. All other
        # completions come solely from the original detailed native sample.
        normalizer += q_zero + hold*(weight-zero)
        moment += zero**2/q_zero + (weight-zero)/hold
    # All eight endpoint patterns have the same number of complete balanced raw words.
    assert normalizer == sum(raw.values())
    assert 1 <= moment/normalizer <= (2/c)**3
    return sum(sizes)**3


if __name__ == "__main__":
    ns = (2, 4, 6, 8, 10, 12)
    result = [shell_and_view_checks(n) for n in ns]
    geometry = sum(translate_majorants(n) for n in ns)
    detailed = sum(native_retention(n, flag) for n in (4, 6, 8, 10) for flag in (False, True))
    print(f"{sum(p for p, _ in result)} signed local-view atoms and {sum(s for _, s in result)} forced shells.")
    print(f"{geometry} three-part shell profiles with exact eight-, four-, and one-word bounds.")
    print(f"Balanced native helper retention on {detailed} raw words across eight signed prints, by symmetry.")
