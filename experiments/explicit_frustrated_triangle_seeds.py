"""Uniform ternary small-bias starts and exact densities for frustrated triangles."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

from frustrated_cactus_cluster import direct_spin_rows, wall_words
from frustrated_cactus_seed_budget import conditional_ratio, parameters


def digits(value, length):
    out = []
    for _ in range(length):
        value, digit = divmod(value, 3)
        out.append(digit)
    return tuple(out)


def remainder(polynomial, monic):
    work = list(polynomial)
    degree = len(monic) - 1
    for j in range(len(work)-1, degree-1, -1):
        coefficient = work[j]
        if coefficient:
            for i in range(degree):
                pos = j - degree + i
                work[pos] = (work[pos] - coefficient * monic[i]) % 3
    return work[:degree]


def trimmed(coefficients):
    coefficients = list(coefficients)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    return coefficients


def has_common_factor(first, second):
    a, b = trimmed(first), trimmed(second)
    while b:
        # In F_3 each nonzero scalar is its own inverse.
        monic = [(value * b[-1]) % 3 for value in b]
        a, b = monic, trimmed(remainder(a, monic))
    return len(a) > 1


@lru_cache
def modulus(degree):
    for value in range(1, 3**degree):
        if value % 3 == 0:
            continue
        candidate = digits(value, degree) + (1,)
        power = [0, 1]
        for _ in range(degree//2):
            cube = [0] * (3*len(power)-2)
            for j, coefficient in enumerate(power):
                cube[3*j] = coefficient
            power = remainder(cube, candidate)
            difference = list(power) + [0] * max(0, 2-len(power))
            difference[1] = (difference[1]-1) % 3
            # Every irreducible of degree d divides X^(3^d)-X.
            if has_common_factor(candidate, difference):
                break
        else:
            return candidate
    raise AssertionError("Missing irreducible polynomial")


def multiply(x, y, poly):
    degree = len(poly)-1
    coefficients = [0] * (2*degree-1)
    b = digits(y, degree)
    for i, a in enumerate(digits(x, degree)):
        for j, v in enumerate(b):
            coefficients[i+j] += a*v
    reduced = remainder([z % 3 for z in coefficients], poly)
    return sum(a * 3**i for i, a in enumerate(reduced))


def field_word(index, length, poly):
    q = 3**(len(poly)-1)
    pair, c = divmod(index, 3)
    y, z = divmod(pair, q)
    if y == 0:
        return (c,) * length
    word = []
    for _ in range(length):
        word.append((c + y % 3) % 3)
        y = multiply(y, z, poly)
    return tuple(word)


@dataclass(frozen=True)
class SeedGroup:
    length: int
    poly: tuple
    alphabet: int
    bits: int
    direct: bool

    def word(self, index):
        if self.direct:
            return digits(index, self.length)
        return field_word(index, self.length, self.poly)

    def multiplicity(self, index):
        times, extra = divmod(1 << self.bits, self.alphabet)
        return times + int(index < extra)


def make_group(length, degree, k):
    field_size = 3**(2*degree+1)
    direct = length <= 2*degree+1
    alphabet = 3**length if direct else field_size
    bits = (alphabet * (k+1)**2 - 1).bit_length()
    return SeedGroup(length, () if direct else modulus(degree), alphabet, bits, direct)


def seed_plan(k, sweeps=None):
    """O(k beta^(2s)) fixed bits. Omit sweeps to initialize from k alone."""
    if k < 1 or (sweeps is not None and sweeps < 1):
        raise ValueError("Use at least one triangle and one sweep")
    level = 0
    power = 1
    while 3*power <= k+1:
        power *= 3
        level += 1
    level = max(1, level)
    if sweeps is None:
        s0 = 1
        while k > 2*level * 9**s0:
            s0 += 1
        strength = F(5, 9)**s0 / F(27, 28)
    else:
        strength = parameters(F(1, 3), sweeps)[2]
    m = min(k, max(1, level // strength**2))
    degree, q = 1, 3
    while q < m*(k+1)**3:
        degree += 1
        q *= 3
    return tuple(make_group(min(m, k-start), degree, k) for start in range(0, k, m))


def starting_positions(seed, plan):
    positions = []
    if seed < 0:
        raise ValueError("The seed must be nonnegative")
    for group in plan:
        seed, index = divmod(seed, 1 << group.bits)
        positions.extend(group.word(index % group.alphabet))
    if seed:
        raise ValueError("Seed exceeds the fixed budget")
    return tuple(positions)


def starting_spin(positions, signs):
    k = len(positions)
    center = word = 0
    for j, failed in enumerate(positions):
        edges = (signs >> (3*j)) & 7
        if edges.bit_count() % 2 != 1:
            raise ValueError("Each triangle must have odd sign parity")
        second = center ^ (edges & 1) ^ int(failed == 0)
        third = second ^ ((edges >> 1) & 1) ^ int(failed == 1)
        word |= (center + 2*second + 4*third) << (3*j)
        center = third ^ ((signs >> (3*k+j)) & 1)
    return word


def group_ratio(group, outcomes, delta):
    numerator = sum(group.multiplicity(i) * conditional_ratio(group.word(i), outcomes, delta)
                    for i in range(group.alphabet))
    return numerator / (1 << group.bits)


def endpoint_probability(walls, k, s, plan):
    """Probability of either specified spin lift with the given endpoint wall word."""
    if walls < 0 or walls >> (4*k-1):
        return F(0)
    _, visible, delta, _ = parameters(F(1, 3), s)
    outcomes = []
    for j in range(k):
        pattern = (walls >> (3*j)) & 7
        if pattern not in (1, 2, 4, 7):
            return F(0)
        outcomes.append(3 if pattern == 7 else pattern.bit_length()-1)
    bridge_ones = (walls >> (3*k)).bit_count()
    bridge = F(1, 4) * (1-F(1, 3)**s)
    probability = F(1, 2) * bridge**bridge_ones * (1-bridge)**(k-1-bridge_ones)
    triples = outcomes.count(3)
    probability *= (1-visible)**triples * (visible/3)**(k-triples)
    offset = 0
    for group in plan:
        probability *= group_ratio(group, outcomes[offset:offset+group.length], delta)
        offset += group.length
    return probability


def character_checks():
    tested = 0
    for degree, length in ((1, 4), (2, 4)):
        poly = modulus(degree)
        q = 3**degree
        population = 3*q*q
        words = [field_word(i, length, poly) for i in range(population)]
        for h in product(range(3), repeat=length):
            if not any(h):
                continue
            bins = Counter(sum(a*b for a, b in zip(h, w)) % 3 for w in words)
            square = sum(v*v for v in bins.values()) - sum(bins[i]*bins[j]
                                                           for i, j in ((0, 1), (1, 2), (2, 0)))
            assert square * q*q <= population**2 * (length-1)**2
            if sum(h) % 3:
                assert square == 0
            tested += 1
    return tested


def mask_checks():
    tested = outcomes = 0
    delta = F(1, 4)
    for degree, length in ((1, 4), (2, 4)):
        poly = modulus(degree)
        q = 3**degree
        words = Counter(field_word(i, length, poly) for i in range(3*q*q))
        moments = defaultdict(lambda: [F(0), F(0), F(0)])
        for y in product(range(4), repeat=length):
            mask = tuple(j for j, state in enumerate(y) if state != 3)
            b = len(mask)
            g = sum(n*conditional_ratio(w, y, delta) for w, n in words.items()) / (3*q*q)
            floor_cube = (1-3*delta**2+2*delta**3)**b
            assert g**3 >= floor_cube
            sums = moments[mask]
            sums[0] += g / 3**b
            sums[1] += (g-1)**2 / 3**b
            sums[2] += 1 / (3**b * g)
            outcomes += 1
        for mask, (mean, variance, inverse) in moments.items():
            b = len(mask)
            cap = F(length-1, q)**2 * ((1+2*delta**2)**b-1)
            assert mean == 1 and variance <= cap
            assert (inverse-1)**3 * (1-3*delta**2+2*delta**3)**b <= cap**3
            tested += 1
    return tested, outcomes


def spin_checks():
    k = 2
    signs = (1 << (4*k-1)) - 1
    walls = wall_words(k, signs)
    denominator, rows = direct_spin_rows(k, walls, F(1, 3))
    checks = 0
    for plan in (seed_plan(k, 2), seed_plan(k), (SeedGroup(2, modulus(1), 27, 8, False),)):
        bits = sum(group.bits for group in plan)
        starts = Counter(starting_spin(starting_positions(seed, plan), signs) for seed in range(1 << bits))
        law = [F(starts[w], 1 << bits) for w in range(1 << (3*k))]
        for steps in (1, 2, 3):
            law = [sum(p * entry for p, entry in zip(law, column)) / denominator
                   for column in zip(*rows)]
            for word, w in enumerate(walls):
                assert endpoint_probability(w, k, steps, plan) == law[word]
                checks += 1
    return checks


if __name__ == "__main__":
    characters = character_checks()
    masks, outcomes = mask_checks()
    spins = spin_checks()
    plan = seed_plan(10**6)
    bits = sum(group.bits for group in plan)
    assert len(starting_positions(1, plan)) == 10**6
    print(f"Verified {characters} ternary character bounds and {outcomes} outcomes on {masks} masks.")
    print(f"Verified {spins} complete spin probabilities by direct signed-cluster iteration.")
    print(f"At k=1,000,000 the k-only initializer uses {bits} fair bits in {len(plan)} groups.")
