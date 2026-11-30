"""Check Feige's degree-five map and the local laws of the true folded quotient."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_value_relaxations_on_the_weighted_signed_sat_print import clause_loss, xor_packet


def five_occurrence_print(source):
    copies = defaultdict(list)
    encoded = []
    dependency = {}
    next_name = 1
    for clause in source:
        row = []
        for literal in clause:
            copy = next_name
            next_name += 1
            dependency[copy] = abs(literal)
            copies[abs(literal)].append(copy)
            row.append(copy if literal > 0 else -copy)
        encoded.append(tuple(row))
    fillers = []
    for cycle in copies.values():
        assert len(cycle) >= 2
        for left, right in zip(cycle, cycle[1:] + cycle[:1]):
            for pos, neg in ((left, right), (right, left)):
                y, a, b = range(next_name, next_name + 3)
                next_name += 3
                encoded.append((pos, -neg, -y))
                encoded.extend((y, sa * a, sb * b) for sa, sb in product((1, -1), repeat=2))
                for dummy in (y, a, b):
                    dependency[dummy] = 0
                fillers.extend((a, b))
    assert len(fillers) % 3 == 0
    encoded.extend(tuple(fillers[i:i+3]) for i in range(0, len(fillers), 3))
    assert len(encoded) == 35 * len(source)
    assert all(len(set(map(abs, row))) == 3 for row in encoded)
    assert Counter(abs(v) for row in encoded for v in row) == Counter({v: 5 for v in dependency})
    return encoded, dependency, copies


def degree_five_controls():
    old_names = tuple(range(1, 6))
    rhs = {scope: int(i == 0) for i, scope in enumerate(combinations(old_names, 3))}
    source = [row for scope, bit in rhs.items() for row in xor_packet(scope, bit)]
    rows, dependency, copies = five_occurrence_print(source)
    degree = max(map(len, copies.values()))
    all_words = []
    for word in product((0, 1), repeat=len(old_names)):
        raw = dict(zip(old_names, word))
        raw[0] = 1
        lifted = {v: raw[x] for v, x in dependency.items()}
        assert clause_loss(raw, source) == clause_loss(lifted, rows)
        all_words.append((clause_loss(raw, source), lifted))
    assert min(t for t, _ in all_words) == 1 and degree == 24

    checked = 0
    for row in rows:
        footprint = tuple(sorted({dependency[abs(v)] for v in row} - {0}))
        for old in product((0, 1), repeat=len(footprint)):
            if len(footprint) == 3 and sum(old) % 2 != rhs[footprint]:
                continue
            raw = dict(zip(footprint, old))
            raw[0] = 1
            assert any(raw[dependency[abs(lit)]] != int(lit < 0) for lit in row)
            checked += 1

    rng = Random(13217)
    all_sites = tuple(dependency)
    for t in range(256):
        _, selected = rng.choice(all_words)
        word = dict(selected)
        for site in rng.sample(all_sites, t % 37):
            word[site] ^= 1
        majority = {v: int(2 * sum(word[i] for i in group) >= len(group))
                    for v, group in copies.items()}
        assert 4 * clause_loss(majority, source) <= degree * clause_loss(word, rows)
    print("Exact-five sites, clauses, canonical lifts, supported row atoms, majority repairs",
          len(dependency), len(rows), len(all_words), checked, 256, flush=True)


def folded(mask, domain):
    assert mask & ~domain == 0
    opposite = domain ^ mask
    return min(mask, opposite), int(opposite < mask)


def submasks(mask):
    value = mask
    while True:
        yield value
        if not value:
            return
        value = (value - 1) & mask


def proper_tokens(domain, axis, forced_bit):
    forced = sum(1 << z for z in range(8) if (domain >> z) & 1 and (z >> axis) & 1 == forced_bit)
    optional = domain ^ forced
    for mask in submasks(domain):
        first = folded(mask, domain)
        for noise in submasks(optional):
            second_mask = mask ^ forced ^ noise
            second = folded(second_mask, domain)
            if first[0] != second[0]:
                yield first, second, optional, noise


def read(site, label):
    mask, negated = site
    return ((mask >> label) & 1) ^ negated


def native_star_replay(banks, label, active, decorated):
    ordinary, values = [], {}
    for bank, pairs in enumerate(banks):
        for (a, i), (b, j) in pairs:
            # The sampled injection makes each port index distinct in this star.
            ai, bj = i + 1, j + 1
            values[ai], values[bj] = (a[0] >> label) & 1, (b[0] >> label) & 1
            for partner in range(2):
                pivot = 74 + partner
                values[pivot] = active
                ordinary.append((pivot if bank == 0 else -pivot,
                                 -ai if a[1] ^ partner else ai,
                                 -bj if b[1] ^ partner else bj))
    anchor, largest, blocks = print_native(ordinary, decorated)
    values[anchor] = 0
    cursor = anchor
    for old, block in zip(ordinary, blocks):
        state = 0
        for lit in old:
            before = state
            state |= values[abs(lit)] ^ (lit < 0)
            values[cursor+1] = state
            values[cursor+2] = values[cursor+3] = 1
            cursor += 3
            if decorated:
                cursor += 1
                values[cursor] = 1 ^ before
        cursor += 1
        values[cursor] = 0
        assert state == 1 and clause_loss(values, block) == 0
    assert cursor == largest
    return sum(map(len, blocks))


def folded_context_controls():
    tokens = {}
    atoms = 0
    for forbidden, axis, chosen in product(range(8), range(3), range(2)):
        domain = 255 ^ (1 << forbidden)
        bag = []
        for first, second, _, _ in proper_tokens(domain, axis, chosen):
            bag.append((first, second))
            for z in range(8):
                if z == forbidden:
                    continue
                if (z >> axis) & 1 == chosen:
                    assert read(first, z) != read(second, z)
                atoms += 1
        tokens[forbidden, axis, chosen] = bag

    rng = Random(314159)
    stars = projections = printed = 0
    for f0, f1 in combinations(range(8), 2):
        for axis in range(3):
            indices = rng.sample(range(73), 60)
            banks = []
            for arm in (0, 1):
                rows = []
                for j in range(15):
                    f = (f0, f1)[j % 2]
                    a, b = rng.choice(tokens[f, axis, arm])
                    start = 30 * arm + 2 * j
                    rows.append(((a, indices[start]), (b, indices[start+1])))
                banks.append(rows)
            for z in set(range(8)) - {f0, f1}:
                def site_value(endpoint):
                    signed, _ = endpoint
                    return read(signed, z)
                equal = [sum(site_value(a) == site_value(b) for a, b in bank) for bank in banks]
                assert equal[(z >> axis) & 1] == min(equal) == 0
                for complement in (0, 1):
                    failures = [sum(site_value(a) == site_value(b) == complement for a, b in bank)
                                for bank in banks]
                    assert min(failures) == 0
                if axis == 0 and f0 == 0:
                    for decorated in (False, True):
                        printed += native_star_replay(banks, z, (z >> axis) & 1, decorated)
                stars += 1
            d0, d1 = 255 ^ (1 << f0), 255 ^ (1 << f1)
            shared_masks = {folded(m, d0)[0] for m in submasks(d0)} & {
                folded(m, d1)[0] for m in submasks(d1)}
            for stored in shared_masks:
                for z in set(range(8)) - {f0, f1}:
                    expected = (stored >> z) & 1
                    assert read(folded(stored, d0), z) == read(folded(stored, d1), z) == expected
                    projections += 1
    print("Supported local folded atom checks, mixed 60-port words, shared-mask reads, native rows",
          atoms, stars, projections, printed, flush=True)


def covered_optional_sets():
    # At an unsatisfied old clause the three chosen optional sets cover all seven labels.
    rng = Random(417)
    e = Fraction(1, 8)
    tested = 0
    for forbidden in range(8):
        domain = 255 ^ (1 << forbidden)
        mask_names = sorted({folded(m, domain)[0] for m in submasks(domain)})
        bit_slot = {name: i for i, name in enumerate(mask_names)}
        trial_words = [rng.getrandbits(len(mask_names)) for _ in range(8)]
        trial_words.extend(sum(((name >> z) & 1) << i for i, name in enumerate(mask_names))
                           for z in range(8) if z != forbidden)
        for word in trial_words:
            def answer(mask):
                name, opposite = folded(mask, domain)
                return ((word >> bit_slot[name]) & 1) ^ opposite
            critical = Fraction()
            for axis in range(3):
                forced = sum(1 << z for z in range(8)
                             if (domain >> z) & 1 and ((z ^ forbidden) >> axis) & 1 == 0)
                optional = domain ^ forced
                for noise in submasks(optional):
                    change = forced ^ noise
                    # The full-complement collision is automatically noncritical.
                    count = sum(answer(m) == answer(m ^ change) == 0 for m in submasks(domain))
                    critical += (Fraction(count, 128) * e**noise.bit_count()
                                 * (1-e)**(optional.bit_count()-noise.bit_count()))
            assert critical >= e / 2
            tested += 1
    for u in range(1, 10):
        delta = Fraction(1, 1 << 25)
        rho = delta**2 / (16 * 35**u)
        # c=delta^(3^u) decreases at least by 1/5 each time u increases.
        budget = 10 * delta**3 + 2 * 5**u * rho
        assert budget < delta**2 / 32
    for indices in range(60, 95):
        assert prod((Fraction(1, 2) - Fraction(j, indices) for j in range(4))) > Fraction(1, 32)
    print("Full false-corner Fourier checks, interference budgets, injection floors",
          tested, 9, 35, flush=True)


if __name__ == "__main__":
    degree_five_controls()
    folded_context_controls()
    covered_optional_sets()

