"""Check dense cut dependencies, switch minors and the conditional thermal sampler."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, prod
from random import Random

from cut_rank_of_projected_terminal_laws import cut_rank, symmetric_rows
from product_weights_on_repeated_terminal_witnesses import nonsingular_minor
from tagged_terminal_parity import apply, dot, rank
from thermal_xor_forest_proposal import bernoulli_word


def kernel_vectors(checks, flags):
    return [v for v in range(1 << flags.bit_length())
            if not (v & ~flags) and all(dot(v, row) == 0 for row in checks)]


def projectable(checks, flags, visible):
    return rank(row & (flags ^ visible) for row in checks) == rank(row & flags for row in checks)


def switch_minors(n, checks):
    kernel = kernel_vectors(checks, (1 << n) - 1)
    basis = []
    for word in kernel:
        if rank(basis + [word]) > len(basis):
            basis.append(word)
    slots = min(3, n)
    entries = []
    switches = {}
    for slot in range(slots):
        for i, vector in enumerate(basis):
            left = n + slots + 2 * (slot * len(basis) + i)
            right = left + 1
            entries.extend([(left, right), (right, n + slot)])
            entries.extend((j, left) for j in range(n) if vector >> j & 1)
            switches[slot, i] = (1 << left) | (1 << right)
    size = n + slots + 2 * slots * len(basis)
    matrix = symmetric_rows(size, entries)
    assert cut_rank(matrix, n) == len(basis) == n - rank(checks)
    tests = 0
    for s in range(slots + 1):
        for choices in product(range(1 << len(basis)), repeat=s):
            selected = ((1 << s) - 1) << n
            columns = []
            for j, coefficients in enumerate(choices):
                columns.append(apply(basis, coefficients))
                for i in range(len(basis)):
                    if coefficients >> i & 1:
                        selected |= switches[j, i]
            for t in range(1 << n):
                expected = t.bit_count() == s and rank(v & t for v in columns) == s
                assert nonsingular_minor(matrix, selected | t) == expected
                tests += 1
    return tests


@cache
def theta(s):
    return prod((F(2**j - 1, 2**j) for j in range(1, s + 1)), start=F(1))


def rank_fractions(n, checks):
    passing = {}
    for flags in range(1 << n):
        kernel = kernel_vectors(checks, flags)
        for t in range(1 << n):
            if t & ~flags:
                continue
            s = t.bit_count()
            good = sum(rank(v & t for v in columns) == s for columns in product(kernel, repeat=s))
            passing[flags, t] = F(good, len(kernel)**s)
            assert passing[flags, t] == theta(s) * projectable(checks, flags, t)
    return passing


def conditional_laws(rates, q, checks, passing):
    n = len(rates)
    direct = [F(0) for _ in range(1 << n)]
    weighted_minors = direct.copy()
    recovery = [p*(1-q)/(q*(1-p)) for p in rates]
    scored = direct.copy()
    failure_mass = F(0)
    flag_rates = [p / q for p in rates]
    for (flags, t), probability in passing.items():
        s = t.bit_count()
        weight = bernoulli_word(flag_rates, flags) * q**s * (1-q)**(flags.bit_count()-s)
        success = projectable(checks, flags, t)
        direct[t if success else 0] += weight
        weighted_minors[t] += weight * probability / theta(s)
        if success:
            conditional = prod(chance if flags >> i & 1 else 1 - chance
                               for i, chance in enumerate(recovery) if not t >> i & 1)
            scored[t] += bernoulli_word(rates, t) * conditional
        else:
            failure_mass += weight
    weighted_minors[0] += failure_mass
    scored[0] += failure_mass
    assert direct == weighted_minors == scored and sum(direct) == 1
    return direct


def joint_control():
    checks = (0b1101, 0b1110)
    passing = rank_fractions(4, checks)
    q = F(4, 5)
    moment = F(0)
    envelope = F(1)
    words = 0
    for ext, ext_prob in enumerate((F(3, 7), F(4, 7))):
        rates = ([F(1, 5), F(3, 4), F(2, 3), F(2, 5)] if ext == 0
                 else [F(4, 5), F(1, 2), F(1, 4), F(3, 5)])
        law = [F(0) for _ in range(16)]
        for twist in (0, 15):
            translated = [1-p if twist >> i & 1 else p for i, p in enumerate(rates)]
            cond = conditional_laws(translated, q, checks, passing)
            for t, value in enumerate(cond):
                law[t ^ twist] += value / 2
        assert sum(law) == 1
        for word, mass in enumerate(law):
            target = bernoulli_word(rates, word)
            assert mass > 0
            moment += ext_prob * target**2 / mass
            envelope = max(envelope, target / mass)
            words += 1
    return len(passing), words, moment, envelope


@cache
def tail(remaining, need, prob):
    if need <= 0:
        return F(0)
    if need > remaining:
        return F(1)
    return sum(comb(remaining, i) * prob**i * (1-prob)**(remaining-i) for i in range(need))


def build_intersections(length, deficiency, label_bits):
    threshold = (length + 15) // 16
    events = []
    for u, v in combinations_with_replacement(range(1, 1 << deficiency), 2):
        for a in range(1, 1 << label_bits):
            events.append((u, v, a, F(1, 4 if u == v else 8)))
    alphabet = range(1 << (deficiency + label_bits))
    contribution = [[dot(c, u) * dot(c, v) * dot(c >> deficiency, a) for u, v, a, _ in events]
                    for c in alphabet]
    hits = [0] * len(events)
    expected = sum(tail(length, threshold, p) for _, _, _, p in events)
    assert expected < 1
    rows = [0] * (deficiency + label_bits)
    for position in range(length):
        estimates = [sum(tail(length-position-1, threshold-hits[i]-value, events[i][3])
                         for i, value in enumerate(added)) for added in contribution]
        assert sum(estimates) / len(alphabet) == expected
        column = min(alphabet, key=estimates.__getitem__)
        expected = estimates[column]
        hits = [old + new for old, new in zip(hits, contribution[column])]
        for j in range(len(rows)):
            rows[j] |= ((column >> j) & 1) << position
    assert min(hits) >= threshold and expected == 0
    return rows[:deficiency], rows[deficiency:]


def translation_control():
    n = 96
    h, g = build_intersections(n, 2, 2)
    dependencies = [apply(h, x) for x in range(1, 1 << len(h))]
    masks = [apply(g, x) for x in range(1 << len(g))]
    min_intersection = min((x & y & a).bit_count() for x in dependencies for y in dependencies
                           for a in masks[1:])
    full = (1 << n) - 1
    rng = Random(241130)
    words = [rng.getrandbits(n) for _ in range(1024)]
    for mask, support in product(masks, dependencies):
        for _ in range(8):
            words.append(mask ^ (support | (rng.getrandbits(n) & ~support)))
    excluded = 0
    for word in words:
        bad = sum(any(2 * (support & (full ^ word ^ mask)).bit_count() < min_intersection
                      for support in dependencies) for mask in masks)
        assert bad <= 1
        excluded += bad
    assert excluded > 0
    return len(words), min_intersection, excluded


if __name__ == "__main__":
    minors = sum(switch_minors(n, h) for n, h in ((3, (7,)), (4, (13, 14)), (4, (15,))))
    pairs = sum(len(rank_fractions(4, h)) for h in ((7, 11), (9, 14), (15,)))
    more, words, moment, envelope = joint_control()
    masks, intersection, excluded = translation_control()
    print(f"Verified {minors:,} raw terminal matrix minors and {pairs+more} rank-survival fractions.")
    print(f"Verified {words} full exterior/output atoms with C={float(moment):.8f}, D={float(envelope):.8f}.")
    print(f"Verified {masks} word tests for explicit masks. Minimum triple intersection {intersection}; "
          f"{excluded} bad masks detected.")
