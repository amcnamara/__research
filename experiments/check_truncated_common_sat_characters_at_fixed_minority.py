"""Exact nonlinear autocorrelations, a rare projection failure, and two numbered witness formats."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb
from random import Random

from check_common_left_questions_at_the_odd_sat_price_crossing import price
from check_sat_loss_at_five_row_junctions import print_native
from odd_right_characters_from_recovered_signed_sat_domains import recovered_odd_exterior
from odd_right_labels_for_conditioned_folded_sat_queries import SharedRightCharacters, project
from optimized_pivot_prices_for_odd_sat_characters import minority_word, numbered_fixed_exterior_pair
from odd_sat_prices_on_multiply_signed_scopes import equally_incompatible_cycles
from recovering_original_clauses_from_repeated_query_evaluations import OriginalClauses
from truncated_common_characters_on_two_hole_sat_scopes import numbered_truncated_common_word, truncated_labels


def parity(x):
    return x.bit_count() % 2


def model_at(k):
    scopes = tuple(tuple(range(3*i+1, 3*i+4)) for i in range(k))
    rows = [row for a, b, c in scopes for row in ((a, b, c), (-a, b, c))]
    return scopes, SharedRightCharacters(rows), rows


def projection_controls():
    checks = Counter()
    for k in range(1, 7):
        scopes, model, _ = model_at(k)
        selected = truncated_labels(model, scopes)
        r = ceil(F(167*k, 500))
        assert len(selected) == sum(comb(k, j)*2**j for j in range(r+1))
        assert len(set(selected)) == len(selected) and len(selected) % 2
        for axes in product(range(3), repeat=k):
            projected = Counter(project(y, axes) for y in selected)
            odd = {z for z, count in projected.items() if count % 2}
            # Bit 0 is the hole displacement. The first permitted unit displacement is bit 1.
            good = axes.count(1) <= r
            assert (odd == {0}) == good
            assert (0 in odd) == good
            checks["correct projection arms" if good else "failing projection arms"] += 1
        checks["full supports"] += len(selected)
    configs = [(target, None) for target in range(8)]
    configs.extend((target, target ^ displacement) for target in range(8) for displacement in range(1, 8))
    scopes = ((1, 2, 3), (4, 5, 6))
    for first, second in product(configs, repeat=2):
        rows = []
        center = {}
        special = []
        for (target, extra), s in zip((first, second), scopes):
            for h in (target, extra):
                if h is not None:
                    rows.append(tuple(-v if h >> i & 1 else v for i, v in enumerate(s)))
            center.update((v, target >> i & 1) for i, v in enumerate(s))
            special.append(next(i for i in range(3) if (target ^ (1 << i)) != extra))
        model = SharedRightCharacters(rows, center)
        labels = truncated_labels(model, scopes)
        assert len(labels) == 5
        target = first[0]+8*second[0]
        for axes in product(range(3), repeat=2):
            hits = Counter(project(y, axes) for y in labels)
            actual = {z for z, count in hits.items() if count % 2}
            expected = project(target, axes)
            assert (actual == {expected}) == (expected in actual) == (tuple(special) != axes)
            checks["two signed light scopes and both designations"] += 1
    return dict(checks)


def nonlinear_noise():
    """Integrate the first uniform mask via its three independent linear features."""
    points = list(product(range(2, 8), repeat=2))
    def mask(x, y):
        return sum(1 << j for j, pair in enumerate(points) if pair[0] in x and pair[1] in y)
    # Two local triples with XOR zero produce a nonlinear kernel on the 36-input common cube.
    t0, t1 = {2, 4, 6}, {3, 4, 7}
    base = mask(t0, t0)
    kernels = (mask(t1 ^ t0, t0), mask(t0, t1 ^ t0))
    chars = [base ^ (kernels[0] if j & 1 else 0) ^ (kernels[1] if j & 2 else 0) for j in range(4)]
    rosters = []
    for support in chars:
        groups = {}
        for i, (x, y) in enumerate(points):
            if support >> i & 1:
                groups.setdefault((x//2, y//2), []).append(i)
        assert len(groups) == 9 and all(len(g) % 2 for g in groups.values())
        rosters.append(sum(1 << g[-1] for g in groups.values()))
    assert any(c != reps for c, reps in zip(chars, rosters))
    features = (base, *kernels)
    def signature(s):
        return sum(parity(s & t) << i for i, t in enumerate(features))
    columns = [signature(1 << i) for i in range(36)]
    image = {0}
    for col in columns:
        image |= {x ^ col for x in image}
    assert len(image) == 8
    full = (1 << 36)-1
    def sign(table, state):
        return (-1)**((state & 1) ^ (table >> (state >> 1) & 1))
    def fourier(table):
        return [sum((-1)**((table >> x & 1) ^ parity(j & x)) for x in range(4)) for j in range(4)]

    checked = rejected = 0
    for axes in product(range(3), repeat=2):
        for f in range(16):
            optional = sum(1 << i for i, (x, y) in enumerate(points)
                           if f >> (((x >> axes[0]) & 1) + 2*((y >> axes[1]) & 1)) & 1)
            forced = full ^ optional
            eligible = optional.bit_count()
            for c in chars:
                assert parity(c & forced) == 1 ^ (f & 1)
            for denominator in (2, 4, 8):
                masses = Counter({signature(forced): 1})
                for i, col in enumerate(columns):
                    if (optional >> i) & 1:
                        nxt = Counter()
                        for st, mass in masses.items():
                            nxt[st] += mass*(denominator-1)
                            nxt[st ^ col] += mass
                        masses = nxt
                scale = denominator**eligible
                assert sum(masses.values()) == scale
                for table in range(16):
                    other = (table*3+5) % 16
                    phases = (table % 8, (3*table+1) % 8)
                    left, right = fourier(table), fourier(other)
                    direct = sum(mass*sum(sign(table, g ^ phases[0]) * sign(other, g ^ diff ^ phases[1])
                                          for g in range(8)) for diff, mass in masses.items())
                    spectrum = cap = 0
                    for j, (c, reps) in enumerate(zip(chars, rosters)):
                        hits = (c & optional).bit_count()
                        hits_rep = (reps & optional).bit_count()
                        twist = parity(c & forced) ^ ((phases[0] ^ phases[1]) & 1) ^ parity(
                            j & ((phases[0] ^ phases[1]) >> 1))
                        spectrum += (left[j]*right[j]*(-1)**twist*(denominator-2)**hits
                                     *denominator**(eligible-hits))
                        cap += (abs(left[j]*right[j])*(denominator-2)**hits_rep
                                *denominator**(eligible-hits_rep))
                    assert 2*direct == spectrum and abs(spectrum) <= cap
                    # With the first mask fixed, the cross terms need not vanish.
                    fixed = sum(mass*sign(table, phases[0])*sign(other, diff ^ phases[1])
                                for diff, mass in masses.items())
                    rejected += 16*fixed != spectrum
                    checked += 1
    assert rejected
    return checked, rejected, [c.bit_count() for c in chars]


def rational_bounds():
    a = 39_000_000_000
    t, g = 1 << 25, 1810
    eps = F(1, 2**40)
    transfer = 915*(3*eps+5*eps/(1-eps))+15*eps
    assert 38_500_000_000*F(15849, 10000) > 25+g*(t-1)+100
    assert 3**10000 > 1 << 15849
    assert (F(7, 9)**10) < F(1, 8)
    rho = F(a, 500_000_000**2) + F(1, 2**90)
    exact = price(F(0))-F(15, 2)*rho-transfer-F(30, 10**12)
    assert exact > F(2817119, 10**6)
    # Ball size at radius K/64 <= 64^(K/64)*(1+2/64)^K < 2^(K/4).
    assert F(33, 32)**8 < 2 and F(6, 64)+F(1, 8) < F(1, 4)
    assert F(2, 3)**2 < F(1, 2)
    assert 3**1000 < 1 << 1585
    assert F(585, 1000)+2*F(167, 500) == F(1253, 1000)
    assert F(167, 500)-F(1, 3) == F(1, 1500)
    delta = 4_000_000
    worst = F(14, 57)*191_100_000_000
    assert worst < 47_000_000_000
    assert F(delta**2, 2*(47_000_000_000+delta)) > 160
    assert F(9_000_000_000, 1500**2)/(2*F(167, 500)) > 200
    errors = F(15, 2)*(F(2, 2**100)+F(5, t))+transfer+F(30, 10**10)
    def upper(mean):
        height = F(1253, 1000)*(mean+delta)+2
        quiet = 1-F(ceil((height-25)/g), t)
        return price(quiet)+errors
    local = upper(a)
    uniform = upper(worst)
    small = F(15, 4*t)*((F(1585, 1000)*10**10+1)/g+3)+transfer+F(30, 10**10)
    assert local < F(26441, 10000) < uniform < F(45, 16) < exact and small < 1
    return (float(exact), float(local), float(uniform), float(small))


def selected_two_block_words():
    # These same two moving doubles occur on distinct copies of a satisfiable proper-five source.
    single = equally_incompatible_cycles(5, 1, multiple=True)
    assert set(minority_word(single).values()) == {0}
    moving = [single[0], tuple(v+15 for v in single[0])]
    rows = [row for a, b, c in moving for row in ((a, b, c), (-a, b, c))]
    old = OriginalClauses(rows, {}, [[(i, v) for i, v in enumerate(v for s in moving for v in s)]])
    model = SharedRightCharacters(rows)
    exact = set(model.right_labels(moving))
    trunc = set(truncated_labels(model, moving))
    assert len(exact) == 9 and len(trunc) == 5 and trunc < exact
    common = set(x+8*y for x, y in product(range(2, 8), repeat=2))
    domain = sum(1 << (x+8*y) for x, y in product(range(1, 8), repeat=2))
    rng = Random(612881)
    names = {}
    stars = []
    for axes in product(range(3), repeat=2):
        for f in range(1, 8):
            star = []
            used = set()
            for table in (f, 15 ^ f):
                optional = sum(1 << y for y in range(64) if (domain >> y & 1) and table >> project(y, axes) & 1)
                a = next((y for y in sorted(trunc) if optional >> y & 1), None)
                b = next((y for y in sorted(exact-trunc) if optional >> y & 1), None)
                if a is None or b is None:
                    break
                forced = domain ^ optional
                noise = 0
                if sum(forced >> y & 1 for y in trunc) % 2 != 1:
                    noise ^= 1 << a
                if sum((forced ^ noise) >> y & 1 for y in exact) % 2:
                    noise ^= 1 << b
                assert not noise & ~optional
                for slot in range(15):
                    while True:
                        first = rng.getrandbits(64) & domain
                        second = first ^ forced ^ noise
                        addresses = (min(first, first ^ domain), min(second, second ^ domain))
                        if len(set(addresses)) == 2 and used.isdisjoint(addresses):
                            break
                    used.update(addresses)
                    old_value = sum(first >> y & 1 for y in exact) % 2
                    sign = (-1)**(old_value ^ (slot % 2))
                    entry = []
                    for h, addr in zip((first, second), addresses):
                        v = names.setdefault(addr, len(names)+1)
                        entry.append(sign*v if addr == h else -sign*v)
                    star.append(tuple(entry))
            if len(star) == 30:
                stars.append(star)
    assert stars
    ordinary = []
    for i, star in enumerate(stars):
        # Some trial masks belonged to incomplete stars, so reserve the entire allocated prefix.
        pivot = len(names)+1+i
        ordinary.extend((pivot if j < 15 else -pivot, a, b) for j, (a, b) in enumerate(star))
    active = {abs(v) for _, a, b in ordinary for v in (a, b)}
    labels = {tuple(y >> i & 1 for i in range(6)):
              {v: (mask >> y) & 1 for mask, v in names.items() if v in active} for y in common}
    tables = [(tuple(range(6)), labels)]
    center = dict.fromkeys((v for s in moving for v in s), 0)
    exact_bits = recovered_odd_exterior(old, tables, center, repetitions=2)
    small_bits = recovered_odd_exterior(old, tables, center, repetitions=2, choose_support=truncated_labels)
    values = []
    for decorated in (False, True):
        _, _, blocks = print_native(ordinary, decorated)
        printed = [row for block in blocks for row in block]
        rng.shuffle(printed)
        checked = []
        for ext in (exact_bits, small_bits):
            pair = numbered_fixed_exterior_pair(printed, ext)
            for flip, (word, loss) in enumerate(pair):
                assert all(word[v] == b ^ flip for v, b in ext.items())
                assert word.keys() == {abs(v) for row in printed for v in row}
                assert loss == sum(all(word[abs(v)] == (v < 0) for v in row) for row in printed)
            checked.append(tuple(cost for _, cost in pair))
        assert min(checked[0]) > F(45, 16)*len(stars) and checked[1] == (0, 0)
        values.append((len(stars), len(printed), checked))
    return values


def numbered_entry():
    from check_received_common_sat_tables_with_several_forbidden_corners import finite_input
    totals = []
    for decorated in (False, True):
        rows, _ = finite_input("mixed-double", decorated)
        word, loss = numbered_truncated_common_word(rows, 4)
        assert word.keys() == {abs(v) for row in rows for v in row}
        assert loss == sum(all(word[abs(v)] == (v < 0) for v in row) for row in rows) == 0
        totals.append((len(rows), len(word), loss))
    return totals


if __name__ == "__main__":
    print("Projection identities and exactly failed arms", projection_controls(), flush=True)
    print("Uniform common-mask Fourier tests and nonuniform controls", nonlinear_noise(), flush=True)
    print("Exact lower, truncated 39b upper, global repetition upper cost, and small-mean cost",
          rational_bounds(), flush=True)
    print("Supplied two-block tables and complete native words", selected_two_block_words(), flush=True)
    print("Numbered entry on the mixed binary-shortcut inputs", numbered_entry(), flush=True)
