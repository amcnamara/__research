"""Exercise signed count recovery on literal folded moves and independently sample the channel."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from random import Random

from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_qhorn_repair_with_the_same_signed_scope_support import two_sources
from identifying_left_queries_from_opposite_folded_banks import ObservedBanks, bank_scopes
from reading_signed_occurrence_counts_from_folded_sat_banks import signed_occurrences
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, recover_original


def cubic_rules(reverse=False):
    rules = [(tuple(range(3*i, 3*i+3)), [i, 7 ^ i]) for i in range(3)]
    for j in range(3):
        holes = [1, 1 if not reverse else 6, 6] if j == 0 else [j ^ v for v in (0, 3, 5)]
        rules.append(((j, j+3, j+6), holes))
    return rules


class NormalizedArm:
    def __init__(self, counts):
        self.counts = counts
        self.total = sum(counts.values())

    def items(self):
        return ((e, Fraction(c, self.total)) for e, c in self.counts.items())


def exposed_banks(rules):
    """Exact outer weights on two rounds, using only unit moves in each actual inner domain."""
    rng = Random(280169)
    n, relations, _, dictators, received = repeated_tables(rules)
    all_arms = defaultdict(lambda: [Counter(), Counter()])
    unit = 1 << 20
    num_names = num_domains = 0
    for (columns, _), (chosen, lookup) in zip(relations, received, strict=True):
        labels = {x + 8*y: label for label, (x, y) in lookup.items()}
        masks = {}
        def address(a):
            nonlocal num_names
            if a not in masks:
                num_names += 1
                masks[a] = (num_names*421 % 1000003, rng.randrange(2))
            return masks[a]
        for holes in product(*(sorted(set(h)) for _, h in chosen)):
            num_domains += 1
            entries = [y for y in range(64) if y % 8 != holes[0] and y // 8 != holes[1]]
            domain = sum(1 << y for y in entries)
            outer = prod(h.count(a) for (_, h), a in zip(chosen, holes))
            anchor = domain ^ (1 << max(entries))
            marked = {}
            def move(a, z, anchored):
                b = a ^ (1 << z)
                ca, cb = min(a, a ^ domain), min(b, b ^ domain)
                x, sx = address(ca)
                y, sy = address(cb)
                token = (*sorted((x, y)), 1 ^ (a != ca) ^ (b != cb) ^ sx ^ sy)
                if token in marked:
                    assert marked[token][0] == z
                marked[token] = z, anchored or marked.get(token, (z, False))[1]
            walk = 0
            for z in entries:
                move(walk, z, False)
                move(anchor, z, True)
                walk ^= 1 << z
            for k, q in enumerate(columns):
                nums = [0, 0]
                favored = [None, None]
                for token, (z, anchored) in marked.items():
                    side = 1 ^ labels[z][k]
                    all_arms[q][side][token] += outer
                    nums[side] += 1
                    if anchored:
                        favored[side] = token
                for side in (0, 1):
                    assert favored[side] is not None
                    all_arms[q][side][favored[side]] += outer*(unit-nums[side])
    supports, meaning = {}, {}
    for q, arms in all_arms.items():
        keys = tuple(frozenset(arm) for arm in arms)
        law = tuple(map(NormalizedArm, arms))
        assert all(a.total == 25*unit for a in law)
        for k in (0, 1):
            pair = keys[k], keys[1-k]
            assert pair not in supports
            supports[pair] = None, (law[k], law[1-k])
            meaning[pair] = q, k
    return n, supports, dictators, meaning, (num_domains, num_names)


def weighted_fixture(rules):
    n, supports, dictators, meaning, sizes = exposed_banks(rules)
    relations, union = marked_relations(supports)
    original = recover_original(relations, union)
    counts = signed_occurrences(supports, original)
    banks, _ = bank_scopes(supports)
    spelling = {}
    for b, literal in original.bank_literals.items():
        q, orientation = meaning[tuple(frozenset(arm) for arm in banks[b])]
        v, old_flip = dictators[q]
        decoded = v, old_flip ^ orientation ^ (literal < 0)
        assert spelling.setdefault(abs(literal), decoded) == decoded
    actual = Counter()
    for clause, count in counts.items():
        named = []
        for literal in clause:
            v, flip = spelling[abs(literal)]
            named.append((-1 if flip ^ (literal < 0) else 1)*(1+v))
        actual[tuple(sorted(named, key=abs))] += count
    expected = Counter(tuple(sorted(((-1 if h >> k & 1 else 1)*(1+i*n+v)
                                     for k, v in enumerate(s)), key=abs))
                       for i in range(2) for s, holes in rules for h in holes)
    assert actual == expected
    return counts, original, spelling, (len(banks), len(relations), *sizes, sum(actual.values()))


def real_channel():
    rng = Random(1897522)
    corners = ([1, 1, 1, 6, 6], [2, 2, 4, 4, 4])
    domains = {h: sum(1 << z for z in range(64) if z % 8 != h[0] and z // 8 != h[1])
               for h in product(*(set(s) for s in corners))}
    def ambiguous(d):
        space = d ^ (1 << (d.bit_length()-1))
        others = [e ^ (1 << (e.bit_length()-1)) for e in domains.values() if e != d]
        total = 0
        for m in range(1, 4):
            for subset in combinations(others, m):
                common = space
                for e in subset:
                    common &= e
                total += (-1)**(m+1) * (1 << common.bit_count())
        return Fraction(total, 1 << space.bit_count())
    worst = max(map(ambiguous, domains.values()))
    assert 0 < worst < Fraction(1, 32)
    observed = Counter()
    unknown = wrong = 0
    for side in (0, 1):
        for _ in range(12000):
            h = tuple(rng.choice(s) for s in corners)
            d = domains[h]
            g = rng.getrandbits(64) & d
            forced = sum(1 << y for y in range(64) if d >> y & 1 and (y ^ (y >> 3)) & 1 == side)
            # Genuine optional Bernoulli flips, here at e=1/16 to exercise the channel.
            optional = d ^ forced
            for _ in range(4):
                optional &= rng.getrandbits(64)
            other = g ^ forced ^ optional
            a, b = min(g, g ^ d), min(other, other ^ d)
            if a == b:
                unknown += 1
                continue
            votes = []
            for x in (a, b):
                viable = [k for k, e in domains.items() if not x & ~e and x < x ^ e]
                if len(viable) == 1:
                    votes.extend(viable)
            if votes:
                wrong += any(k != h for k in votes)
                for j in range(2):
                    observed[side, j, h[j]] += 1
            else:
                unknown += 1
    assert not wrong
    for (side, j, h), num in observed.items():
        assert round(Fraction(5*num, 12000)) == corners[j].count(h)
    eta = Fraction(1, 1 << 25)
    u = 4
    allowance = 10*eta + 4*eta**(3**u) + 8**u*Fraction(2, 1 << (7**(u-1)))
    assert allowance < Fraction(1, 3000000) < Fraction(1, 10)
    return 24000, unknown, wrong, float(worst), float(allowance)


def same_support():
    observations = []
    for rows in two_sources(12, 3):
        counts = Counter(tuple(sorted(row, key=abs)) for row in rows)
        incident = defaultdict(Counter)
        for row, count in counts.items():
            for v in row:
                incident[abs(v)][row] = count
        for frequency in incident.values():
            assert sum(frequency.values()) == 5
            for row, true in frequency.items():
                for err in (Fraction(-1, 3000000), Fraction(1, 3000000)):
                    assert round(5*(Fraction(true, 5)+err)) == true
        observations.append(counts)
    assert observations[0].keys() == observations[1].keys()
    changed = sum(observations[0][r] != observations[1][r] for r in observations[0])
    return len(observations[0]), changed


def unresolved_laws():
    weights = Counter()
    for p in (Fraction(1, 3), Fraction(2, 3)):
        for k in range(5):
            weights[((1,)*k + (2,)*(4-k), (3,)*4)] += comb(4, k)*p**k*(1-p)**(4-k)/2
    observed = ObservedBanks(weights)
    key = frozenset((1, 2)), frozenset((3,))
    assert observed.identify(1)[key] == (None, None)
    mass, means = observed.identify(1, mixed_means=True)[key]
    assert mass is None and means[1] == {3: 1}
    assert means[0][1] in (Fraction(4, 9), Fraction(5, 9))
    return sorted(means[0].values())


if __name__ == "__main__":
    print("Conditional channel draws, unknowns, erroneous identifications and certified errors", real_channel())
    print("Known opposite-verdict signed support and changed multiplicities", same_support())
    print("Posterior means at a support with two unresolved latent laws", unresolved_laws())
    for reverse in (False, True):
        print("Named queries, repeated scopes, seven-product domains, raw masks and returned clauses",
              weighted_fixture(cubic_rules(reverse))[-1])
