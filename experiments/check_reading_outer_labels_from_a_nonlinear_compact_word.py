"""Literal pair kernels, arbitrary-copy pullback, repeated-game readout and both native prints."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb
from random import Random

from balanced_pivot_degree_reduction import common_price
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from opposed_endpoint_choices_on_compact_sat_stars import complete_printed_exterior
from reading_outer_labels_from_a_nonlinear_compact_word import (
    OuterGame, decode_compact_word, decode_shared_tables, odd_collision_floor,
    read_named_table, right_member, squared_spectrum,
    thinned_projections, undo_native_copies,
)


def flat_bit(bits):
    last = bits[-1]
    return last ^ (sum((a ^ last) & (b ^ last)
                       for a, b in zip(bits[:-1:2], bits[1:-1:2])) & 1)


def kernel_checks(rng):
    checked = masses = lookups = 0
    for size in (3, 5, 7):
        n = 1 << size
        bent = [1-2*flat_bit([(x >> j) & 1 for j in range(size)]) for x in range(n)]
        flat = squared_spectrum(bent)
        assert len(flat) == n//2 and set(flat.values()) == {F(2, n)}
        assert right_member(flat, range(size)) == {j: F(1, size) for j in range(size)}
        first = [rng.choice((-1, 1)) for _ in range(n//2)]
        for table in (bent, first+[-x for x in reversed(first)],
                      [1-2*(x & 1) for x in range(n)]):
            weights = squared_spectrum(table)
            auto = [F(sum(table[x]*table[x ^ shift] for x in range(n)), n) for shift in range(n)]
            for projection in (tuple(j % 2 for j in range(size)), tuple((j+j//2) % 3 for j in range(size))):
                width = 1 << (max(projection)+1)
                for noise in (F(0), F(1, 8), F(1, 2**25)):
                    law = thinned_projections(weights, projection, noise)
                    kernel = []
                    for f in range(width):
                        optional = sum(1 << j for j, z in enumerate(projection) if f >> z & 1)
                        forced = n-1-optional
                        value = F(0)
                        for mask in range(n):
                            if mask & forced:
                                continue
                            k = mask.bit_count()
                            value += noise**k*(1-noise)**(optional.bit_count()-k)*auto[mask | forced]
                        kernel.append(value)
                        checked += 1
                    for a in range(width):
                        coefficient = sum(v*(-1)**((a & ~f).bit_count())
                                          for f, v in enumerate(kernel))/width
                        assert coefficient == (1 if a.bit_count() % 2 else -1)*law[a]
                        masses += 1
                    assert sum((x-y)**2 for x, y in zip(kernel, reversed(kernel)))/(4*width) == sum(
                        v*v for a, v in law.items() if a.bit_count() % 2)
    for _ in range(16):
        right = {('shared', mask): rng.randrange(2) for mask in range(128) if rng.randrange(3)}
        for forbidden in range(8):
            points = [a for a in range(8) if a != forbidden]
            domain = 255 ^ (1 << forbidden)
            weights, member = read_named_table(right, 'shared', points)
            direct = []
            for s in range(128):
                mask = sum(1 << y for j, y in enumerate(points) if s >> j & 1)
                direct.append((-1)**(right.get(('shared', min(mask, domain ^ mask)), 0)
                                     ^ (mask > (domain ^ mask))))
                lookups += 1
            assert weights == squared_spectrum(direct) and sum(member.values()) == 1
            assert set(member) <= set(points)
    return checked, masses, lookups


def scalar_tests():
    fair = common_price(15, F(1, 4))
    checked = 0
    for i, j in product(range(17), repeat=2):
        left, right = F(i, 32), F(j, 32)
        p, d = (left+right)/2, 2*(left-right)
        atoms = [[comb(15, k)*x**k*(1-x)**(15-k) for k in range(16)] for x in (left, right)]
        value = sum(min(a, b)*ga*gb for a, ga in enumerate(atoms[0])
                    for b, gb in enumerate(atoms[1]))/30
        assert value >= common_price(15, p)-F(29, 32)*d*d
        checked += 1
    assert odd_collision_floor(96390) > F(78887, 10**11)
    assert odd_collision_floor(100000) > F(68846, 10**10)
    prices = [fair*(1-F(2, 2**(2**d))) for d in (3, 4)]
    eta = F(1, 2**25)
    assert prices[0]+55*eta+7**3*eta**2/(1-eta) < F(3, 32)
    assert prices[1]-55*eta-7**4*eta**2/(1-eta) > F(3, 32)
    return checked, [float(p) for p in prices]


def five_occurrences(side, gauge):
    rows = [(i+1, side+(i+j) % side+1, 2*side+(i+2*j) % side+1)
            for i in range(side) for j in range(5)]
    return [tuple(-v if gauge.get(v, 0) else v for v in r) for r in rows]


def one_coordinate_tables(rows):
    game = OuterGame(rows)
    return {(t,): {(c,): ((t, scope), {a: (a,) for a in game.allowed[c]})
                   for c, scope in enumerate(map(tuple, game.scopes))}
            for t in (0, 1)}


def repeated_controls(rng):
    gauge = {i: rng.randrange(2) for i in range(1, 10)}
    model = OuterGame(five_occurrences(3, gauge))
    plant = [sum((1-gauge[v]) << j for j, v in enumerate(s)) for s in model.scopes]
    counter = 0
    reports = []
    for u, mode in ((1, 'correlated'), (2, 'correlated'),
                    (2, 'all-free'), (2, 'fixed-tail'), (2, 'dictator')):
        table = {}
        for questions in product(range(len(model.rows)), repeat=u):
            choices = [sorted(model.allowed[c]) for c in questions]
            if mode == 'correlated':
                # The same random branch chooses the entire answer tuple, and the
                # three legal answers vary with all received questions.
                pool = [tuple(rng.choice(s) for s in choices) for _ in range(3)]
            else:
                free = {'dictator': 0, 'fixed-tail': 1, 'all-free': u}[mode]
                pool = list(product(*(choices[i] if i < free else (plant[c],)
                                      for i, c in enumerate(questions))))
            table[questions] = {a: F(count, len(pool)) for a, count in Counter(pool).items()}
        (word, lost, agreement, certified), values, position = model.round_repeated(table)
        ratio = values[position]/values[position-1]
        assert ratio**u >= values[-1] and 0 < ratio <= 1
        assert (1-certified)**2 <= (1+certified)**2*(1-ratio**2)
        assert agreement >= certified and F(lost, len(model.rows)) <= 5*(1-agreement)/2
        assert literal_score(model.rows, word) == lost
        left, right, match, rounded_collision = model.pure_repeated(table)
        literal_agreements = total = 0
        for q, labels in right.items():
            assert all(label in model.allowed[c] for c, label in zip(q, labels))
            for indices in product(range(3), repeat=u):
                variables = tuple(model.scopes[c][j] for c, j in zip(q, indices))
                bits = tuple((a >> j) & 1 for a, j in zip(labels, indices))
                literal_agreements += bits == left[variables]
                total += 1
        assert F(literal_agreements, total) == match >= rounded_collision >= values[-1]
        if mode in ('dictator', 'fixed-tail', 'all-free'):
            d = {'dictator': 0, 'fixed-tail': 1, 'all-free': u}[mode]
            assert values == [F(25, 49)**min(h, d) for h in range(u+1)]
            if d < u:
                assert lost == 0 and agreement == 1
        reports.append((mode, position, values[-1], agreement, lost))
        counter += sum(len(a) for a in table.values())
    # Read every original table before the hybrid on the actual named source.
    # The first tag uses the bent right function and the second tag a dictator.
    source = five_occurrences(5, {})
    tags = one_coordinate_tables(source)
    right = {}
    for index in range(128):
        mask = index << 1
        if mask >= (254 ^ mask):
            continue
        bits = [(index >> j) & 1 for j in range(7)]
        for c, (scope, _) in tags[0,].items():
            right[scope, mask] = flat_bit(bits)
        for c, (scope, _) in tags[1,].items():
            right[scope, mask] = bits[-1]
    for t, expected in ((0, F(25, 49)), (1, F(1))):
        result, norms, _, _, _ = decode_shared_tables(source, right, {(t,): tags[t,]})
        assert norms[-1] == expected and result[1] == literal_score(source, result[0]) == 0
    assert decode_shared_tables(source, right, tags)[3] == (1,)
    return counter, reports


def copy_controls(rng):
    # Three successive two-member signed clouds. The final two replicas have
    # independently supplied (and frequently disagreeing) physical exterior bits.
    previous = [tuple(range(1, 61)), tuple(range(60, 0, -1))]
    next_id = 60
    pullbacks = []
    preferred = {v: 1 for v in range(1, 61)}
    for _ in range(3):
        copies = {}
        for v in sorted({abs(x) for s in previous for x in s}):
            copies[v] = (next_id+1, -next_id-2)
            next_id += 2
        higher = []
        for s in previous:
            for k in (0, 1):
                higher.append(tuple(copies[abs(x)][k ^ (i % 2)]*(1 if x > 0 else -1)
                                    for i, x in enumerate(s)))
        pullbacks.append((previous, copies))
        preferred = {abs(w): preferred[v] ^ (w < 0) for v, pair in copies.items() for w in pair}
        previous = higher
    names = sorted({abs(x) for s in previous for x in s})
    replicas = []
    rows, exterior = [], {}
    for h in range(2):
        rep = {}
        for v in names:
            next_id += 1
            rep[v] = next_id*(1 if rng.randrange(2) else -1)
            exterior[next_id] = preferred[v] ^ (rng.randrange(5) == 0) ^ (rep[v] < 0)
        replicas.append(rep)
        for s in previous:
            next_id += 1
            for j in range(30):
                pair = tuple(rep[abs(x)]*(1 if x > 0 else -1) for x in s[2*j:2*j+2])
                rows.append((next_id if j < 15 else -next_id, *pair))
    results = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        received, names = transformed([r for b in blocks for r in b], rng)
        physical = {abs(names[v]): x ^ (names[v] < 0) for v, x in exterior.items()}
        full, price = complete_printed_exterior(received, physical)
        maps = [{v: names[abs(w)]*(1 if w > 0 else -1) for v, w in rep.items()} for rep in replicas]
        raw, actual, best, reports = undo_native_copies(received, full, len(rows), previous,
                                                        maps, reversed(pullbacks))
        assert actual == literal_score(received, full) == price.failed_rows and 2*best <= actual
        assert len(raw) == 60 and all(spent <= mean for mean, spent in reports)
        assert any(x.denominator != 1 for x, _ in reports)
        # An assembly control joins the same raw names to an explicit pair of
        # one-coordinate games. This tiny cloud is not the PCP's full enumeration.
        small_rows = five_occurrences(5, {})
        tagged = one_coordinate_tables(small_rows)
        right_names = {v: (tagged[v % 2,][((v-1) % 25,)][0], 2*((v-1)//50), 1)
                       for v in range(1, 61)}
        decoded, audit = decode_compact_word(received, full, len(rows), previous, maps,
                                             reversed(pullbacks), right_names, small_rows, tagged)
        (bits, lost, agreement, _), norms, _, _, _ = decoded
        assert lost == literal_score(small_rows, bits) and norms[-1] > F(9, 10)
        assert audit == (actual, best, reports)
        results.append((len(received), actual, best, reports[-1], agreement, lost))
    return results


@cache
def folded_points(d):
    return tuple(divmod(y, 8) for y in range(4096)
                 if all((y >> (3*j) & 7) in (range(1, 8) if j < d else (7,))
                        for j in range(4)))


def native_trace(rng, number=12):
    # One supported trace on a genuine simple degree-five all-positive old source,
    # with four distinct outer copy tags and thirty distinct scopes in each star.
    old = OuterGame(five_occurrences(11, {}))
    domain = sum(1 << y for y in range(4096) if all(y >> (3*j) & 7 for j in range(4)))
    addresses, tables, clauses = {}, {}, []
    for p in range(1, number+1):
        variables = [rng.choice(sorted(old.neighbors)) for _ in range(4)]
        f = sum((i.bit_count() & 1) << i for i in range(16)) ^ rng.choice((0, 65535))
        used = set()
        for slot in range(30):
            while True:
                cq, indices = map(tuple, zip(*(rng.choice(old.neighbors[v]) for v in variables)))
                if cq not in used:
                    break
            used.add(cq)
            forced = fixed_mask(f ^ (65535 if slot >= 15 else 0), indices) & domain
            for _ in range(512):
                first = rng.getrandbits(4096) & domain
                optional = domain ^ forced
                for _ in range(25):
                    optional &= rng.getrandbits(4096)
                second = first ^ forced ^ optional
                answers = []
                for mask in (first, second):
                    data = mask.to_bytes(512, 'little')
                    answers.append(tuple(flat_bit([(data[b] >> j) & 1 for b, j in folded_points(d)])
                                         for d in (3, 4)))
                if (any(x[0] for x in answers)
                        and (not any(x[1] for x in answers)) == (slot % 15 < 4)):
                    break
            else:
                raise AssertionError("no legal inner masks for the requested truth event")
            pair = []
            for mask, ans in zip((first, second), answers):
                canonical = min(mask, domain ^ mask)
                key = cq, canonical
                bits = tuple(x ^ (mask != canonical) for x in ans)
                assert tables.setdefault(key, bits) == bits
                site = addresses.setdefault(key, number+len(addresses)+1)
                pair.append(-site if mask != canonical else site)
            assert abs(pair[0]) != abs(pair[1])
            clauses.append((p if slot < 15 else -p, *pair))
    counts = []
    for decorated in (False, True):
        _, _, blocks = print_native(clauses, decorated)
        received, naming = transformed([r for b in blocks for r in b], rng)
        rates = []
        for index in range(2):
            exterior = {abs(naming[v]): tables[key][index] ^ (naming[v] < 0)
                        for key, v in addresses.items()}
            word, price = complete_printed_exterior(received, exterior)
            rates.append(literal_score(received, word))
            assert rates[-1] == price.failed_rows
        assert rates == [0, 4*number]
        counts.append((len(received), *rates))
    return counts


@cache
def fixed_mask(f, indices):
    return sum(1 << y for y in range(4096)
               if not (f >> sum(((y >> (3*j+c)) & 1) << j for j, c in enumerate(indices)) & 1))


if __name__ == '__main__':
    print("Signed kernels, Fourier masses and shared-mask bits:", kernel_checks(Random(612)))
    print("Binomial curvature and three/four free-coordinate prices:", scalar_tests())
    print("Repeated strategies, threshold races and returned original losses:", repeated_controls(Random(316)))
    print("Inconsistent signed copies on full physical words:", copy_controls(Random(818)))
    print("Two full words on the same four-tag native trace:", native_trace(Random(1991)))
