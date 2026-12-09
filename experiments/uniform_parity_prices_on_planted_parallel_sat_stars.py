"""Price four sign patterns from received stars and complete words at the same parities."""

from collections import Counter, defaultdict
from dataclasses import dataclass, replace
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
    # First-group word at which all its literals are true.
    section: int


def _canon_banks(rows):
    banks = [tuple(sorted(rows[:15])), tuple(sorted(rows[15:]))]
    return tuple(sorted(banks, key=lambda bank: tuple(row[0] for row in bank)))


def received_four_sign_prices(solver, physical):
    """Recover disjoint free pairs, including their contacts with a shared pinned region."""
    incoming = solver.named.canonical(physical)
    free = solver.named.free
    pairs = defaultdict(list)
    contacts = defaultdict(list)
    baseline = 0
    for groups, rows in zip(solver.named.rosters, solver.rows, strict=True):
        endpoints = tuple(v for v in groups if v in free)
        if len(endpoints) == 2:
            pairs[endpoints].append((groups, rows))
        elif endpoints:
            contacts[endpoints[0]].append((groups, rows))
        else:
            costs = [sum((incoming >> i & 1) == a and (incoming >> j & 1) == b
                         for i, a, j, b in bank) for bank in (rows[:15], rows[15:])]
            baseline += min(costs)
    if Counter(v for pair in pairs for v in pair) != Counter({v: 1 for v in free}):
        raise ValueError("the received free pairs must partition all free groups")
    results = []
    for groups, rows in sorted(pairs.items()):
        contacted = set(groups) & contacts.keys()
        if len(contacted) != 1:
            raise ValueError("each free pair needs pinned contacts on exactly one member")
        u, = contacted
        v, = set(groups) - contacted
        results.append(_price_pair(rows + contacts[u], u, v, free, incoming))
    return baseline, tuple(results)


def _price_pair(entries, u, v, free, incoming):
    parallel, unary = [], []
    for groups, rows in entries:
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
    price = (1 + len(unary)) * bank_minimum(15, parity((incoming ^ target) & free[u]))
    bank_map = [[(i, j, a ^ b) for i, a, j, b in bank] for bank in reference]
    desired_flip = parity(incoming & free[u]) ^ parity(incoming & free[v])
    if sum(flip for bank in bank_map for _, _, flip in bank) % 2 != desired_flip:
        bank_map[0] = [(i, j, 1 ^ flip) for i, j, flip in bank_map[0]]
    return FourSignPrice(price, 0, len(unary), u, v, tuple(bank_map[0] + bank_map[1]), target)


def received_four_sign_price(solver, physical):
    baseline, cells = received_four_sign_prices(solver, physical)
    if len(cells) != 1:
        raise ValueError("a single four-sign price needs one received free pair")
    return replace(cells[0], mean=baseline + cells[0].mean, baseline=baseline)


def priced_numbered_word(printed, addresses, centers, physical):
    native = LastCellNativeWords(printed)
    solver = MatchedFiberRepair(native, addresses, centers)
    price = received_four_sign_price(solver, physical)
    loss, word, covered = signed_cover_word(solver, physical)
    return price, loss, word, covered
