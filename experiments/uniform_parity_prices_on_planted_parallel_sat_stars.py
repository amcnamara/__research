"""Price four sign patterns from received stars and complete words at the same parities."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import comb

from coupling_disjoint_sat_stars_at_fixed_bundle_parities import MatchedFiberRepair
from native_words_at_the_last_sat_temperature_after_a_private_message import LastCellNativeWords


def parity(bits):
    return bits.bit_count() % 2


def bank_minimum(width, wanted):
    numerator = sum(min(i, j) * comb(width, i) * comb(width, j)
                    for i in range(width + 1) for j in range(width + 1)
                    if (i + j) % 2 == wanted)
    return Fraction(numerator, 2 ** (2 * width - 1))


def signed_cover_word(solver, physical):
    """Satisfy each free group that has one consistent literal sign at every site."""
    incoming = solver.named.canonical(physical)
    desired = defaultdict(set)
    for rows in solver.rows:
        for i, a, j, b in rows:
            desired[i].add(1 ^ a)
            desired[j].add(1 ^ b)
    word = incoming
    covered = []
    for group, block in solver.named.free.items():
        sites = [i for i in desired if block & (1 << i)]
        if any(len(desired[i]) != 1 for i in sites):
            continue
        section = sum(next(iter(desired[i])) << i for i in sites)
        if parity((incoming ^ section) & block):
            section ^= block & -block
        word = (word & ~block) | section
        covered.append(group)
    loss, full = solver.native.complete(word)
    return loss, full, tuple(covered)


@dataclass(frozen=True)
class FourSignPrice:
    mean: Fraction
    baseline: int
    unary_stars: int
    constrained_group: int
    partner_group: int
    # Tuples contain constrained index, partner index, corresponding sign flip.
    bijection: tuple


def _canon_banks(rows):
    banks = [tuple(sorted(rows[:15])), tuple(sorted(rows[15:]))]
    return tuple(sorted(banks, key=lambda bank: tuple(row[0] for row in bank)))


def received_four_sign_price(solver, physical):
    """Check the four sign packets, all unary contacts and fixed costs before pricing."""
    incoming = solver.named.canonical(physical)
    free = solver.named.free
    one_free = {g for pair in solver.named.rosters if sum(v in free for v in pair) == 1
                for g in pair if g in free}
    if len(free) != 2 or len(one_free) != 1:
        raise ValueError("expected two free groups and contacts on exactly one of them")
    u, = one_free
    v, = free.keys() - one_free
    parallel, unary = [], []
    baseline = 0
    for groups, rows in zip(solver.named.rosters, solver.rows, strict=True):
        if u not in groups:
            if v in groups:
                raise ValueError("unexpected contact on the second free group")
            costs = [sum((incoming >> i & 1) == a and (incoming >> j & 1) == b
                         for i, a, j, b in bank) for bank in (rows[:15], rows[15:])]
            baseline += min(costs)
            continue
        if groups[0] != u:
            rows = tuple((j, b, i, a) for i, a, j, b in rows)
        banks = _canon_banks(rows)
        if v in groups:
            parallel.append(banks)
        else:
            if any((incoming >> j & 1) != b for bank in banks for _, _, j, b in bank):
                raise ValueError("unary contact has a satisfied pinned literal")
            unary.append(banks)
    if len(parallel) != 4:
        raise ValueError("expected four parallel pivots")
    reference = parallel[0]
    left = tuple(tuple((i, a) for i, a, _, _ in bank) for bank in reference)
    for banks in parallel + unary:
        if tuple(tuple((i, a) for i, a, _, _ in bank) for bank in banks) != left:
            raise ValueError("a vulnerable left sign or bank partition changed")
    counts = Counter()
    for banks in parallel:
        phases = []
        for bank, original in zip(banks, reference, strict=True):
            if any(row[2] != ref[2] for row, ref in zip(bank, original, strict=True)):
                raise ValueError("a received opposite-shore pairing changed")
            signs = {row[3] ^ ref[3] for row, ref in zip(bank, original, strict=True)}
            if len(signs) != 1:
                raise ValueError("right signs do not toggle the whole bank")
            phases.append(signs.pop())
        counts[tuple(phases)] += 1
    if counts != Counter({(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): 1}):
        raise ValueError("the four right sign patterns must occur once each")
    target = sum((1 ^ a) << i for bank in reference for i, a, _, _ in bank)
    price = baseline + (1 + len(unary)) * bank_minimum(15, parity((incoming ^ target) & free[u]))
    bank_map = [[(i, j, a ^ b) for i, a, j, b in bank] for bank in reference]
    desired_flip = parity(incoming & free[u]) ^ parity(incoming & free[v])
    if sum(flip for bank in bank_map for _, _, flip in bank) % 2 != desired_flip:
        bank_map[0] = [(i, j, 1 ^ flip) for i, j, flip in bank_map[0]]
    return FourSignPrice(price, baseline, len(unary), u, v, tuple(bank_map[0] + bank_map[1]))


def priced_numbered_word(printed, addresses, centers, physical):
    native = LastCellNativeWords(printed)
    solver = MatchedFiberRepair(native, addresses, centers)
    price = received_four_sign_price(solver, physical)
    loss, word, covered = signed_cover_word(solver, physical)
    return price, loss, word, covered
