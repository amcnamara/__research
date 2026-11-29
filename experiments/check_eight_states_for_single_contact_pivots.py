"""Eight uniform seed states, arbitrary seven-label controls, reconstructed names and native scores."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from random import Random

from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score, transformed
from descending_crossed_pairs_on_the_named_exterior import FOUR_SITE
from packing_extreme_pivot_profiles import H0
from recovering_eight_uniform_states_from_pivot_corners import (
    ALPHA, balanced_frames, coincidence_count, corner_table, eight_state_word, learn_eight_states,
    recover_states, sampled_eight_state_list,
)
from learning_uniform_lists_from_single_contact_pivots import SingleContactSource


MATCHINGS = tuple((128 | (1 << h),) + tuple(
    (1 << ((h+d) % 7)) | (1 << ((h-d) % 7)) for d in (1, 2, 3)) for h in range(7))


def frames(types, rng):
    return [rng.sample(MATCHINGS[h], 4) for h in types]


def native_example(q, n, m, seed):
    assert q > 28 and all(q % i for i in range(2, int(q**.5)+1))
    assert 3 <= n <= q and m == q
    rng = Random(seed)
    left = frames([i % 7 for i in range(n)], rng)
    right = frames([j % 7 for j in range(m)], rng)
    sites = {}
    first = n*m+1
    plant = {}
    for side, lists in (("a", left), ("b", right)):
        for i, frame in enumerate(lists):
            sites[side, i] = (first, first+1)
            old = next(x for x, e in enumerate(frame) if e & 128)
            plant[first], plant[first+1] = old & 1, old >> 1
            first += 2
    for r, v in product(range(1, 29), range(q)):
        sites[r, v] = tuple(range(first, first+3))
        plant.update(dict.fromkeys(sites[r, v], 0))
        first += 3

    rows = []
    total = 0
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            p = i*m+j+1
            if rng.randrange(ALPHA.denominator) < ALPHA.numerator:
                x, y = rng.choice([(u, v) for u, v in product(range(4), repeat=2) if not (a[u] & b[v])])
            else:
                x = rng.choice([u for u in range(4) if not a[u] & 128])
                y = rng.randrange(4)
            assert not (a[x] & b[y] & 128)
            total += (a[x] & b[y]).bit_count()
            pivot = 1 if a[x] & 128 else 0 if b[y] & 128 else rng.randrange(2)
            plant[p] = pivot
            for slot in range(30):
                if slot in (0, 15):
                    u, v = sites["a", i] if slot == 0 else sites["b", j]
                    signs = x if slot == 0 else y
                else:
                    r = slot if slot < 15 else slot-1
                    triple = sites[r, (i+r*j) % q]
                    u, v = triple[i % 3], triple[(i+1) % 3]
                    signs = rng.randrange(1 if pivot == (slot >= 15) else 0, 4)
                rows.append((p if slot < 15 else -p, -u if signs & 1 else u, -v if signs & 2 else v))
    assert literal_score(rows, plant) == 0
    return rows, Q(total, 8*n*m)


def population():
    all_edges = [e for edges in MATCHINGS for e in edges]
    assert len(set(all_edges)) == 28 and all(e.bit_count() == 2 for e in all_edges)
    tables = 0
    signal = {}
    for h, k in product(range(7), repeat=2):
        a, b = MATCHINGS[h], MATCHINGS[k]
        d = sum(not (e & f) for e, f in product(a, b))
        assert d == (12 if h == k else 8)
        law = [[ALPHA*int(not (e & f))/d+(1-ALPHA)*int(not e & 128)/12 for f in b] for e in a]
        assert sum(map(sum, law)) == 1 and law[0][0] == 0
        for x, e in enumerate(a):
            assert sum(law[x]) == ALPHA/4 + (1-ALPHA)*int(x != 0)/3
            for y, f in enumerate(b):
                assert (law[0][y] == 0) == bool(a[0] & f)
                tables += 1
        signal[h, k] = law[0]
    gram = []
    for a, b in product(range(7), repeat=2):
        price = sum(sum(x*y for x, y in zip(signal[a, k], signal[b, k])) for k in range(7))/7
        assert price == ALPHA**2 * (20 if a == b else 13)/672
        gram.append(price)
    stars = [edges for edges in product(*MATCHINGS)
             if all(a & b for a, b in combinations(edges, 2))]
    assert len(stars) == 8 and all(any(all(e & 1 << u for e in t) for u in range(8)) for t in stars)
    # Among measures on a prescribed support, its permutation-symmetric centroid minimizes
    # the largest absolute error on edge sums by convexity and averaging.
    support_tests = 0
    for support in range(1, 256):
        mass = [Q((support >> v) & 1, support.bit_count()) for v in range(8)]
        error = max(abs(mass[u]+mass[v]-Q(1, 4)) for u, v in combinations(range(8), 2))
        assert error >= (0 if support == 255 else Q(3, 28))
        if support.bit_count() == 7:
            assert error == Q(3, 28)
        support_tests += 1
    eight = (1-ALPHA)/16
    seven = eight + ALPHA/672
    four = eight + ALPHA/168
    threshold = (Q(3, 32)-H0+FOUR_SITE)/(16*FOUR_SITE)
    reserve = Q(1, 4096)+Q(1, 50000)
    assert eight+reserve < threshold < seven-reserve < four
    return tables, len(gram), 4**7, support_tests, tuple(map(float, (eight, threshold, seven, four)))


def minimum_positive_conflict():
    prices = Counter()
    for left in product(*MATCHINGS):
        costs = [[sum((2 if i == j else 3) for i, e in enumerate(left) if not e & f)
                  for f in matching] for j, matching in enumerate(MATCHINGS)]
        least = sum(min(row) for row in costs)
        if least == 0:
            least = min(v for row in costs for v in row if v)
        prices[least] += 1
    assert min(prices) == 14 and prices[14] == 176
    return sum(prices.values()), min(prices), prices[14]


def discrimination():
    # Rows of the punctured Walsh matrix supply density vectors and POVM effects.
    # P(u,v) is their exact joint law with one factor d/8 on Bob's effects.
    atoms = 0
    disjoint = []
    for u in range(8):
        row = []
        for v in range(8):
            score = Q(0)
            for i, a in enumerate(MATCHINGS):
                e = next(s for s in a if s & 1 << u)
                for j, b in enumerate(MATCHINGS):
                    f = next(s for s in b if s & 1 << v)
                    score += Q(int(not (e & f)), 12 if i == j else 8)
            row.append(score/49)
            assert row[-1] == (Q(1, 14) if u != v else 0)
        disjoint.append(row)
    for mask in range(1, 256):
        d = mask.bit_count()
        coords = [j for j in range(8) if mask & 1 << j]
        vectors = [[(-1)**((u & j).bit_count()) for j in coords] for u in range(8)]
        assert all(sum(s[i]*s[j] for s in vectors) == 8*int(i == j) for i,j in product(range(d), repeat=2))
        law = [[Q(sum(x*y for x, y in zip(a, b))**2, 64*d) for b in vectors] for a in vectors]
        assert all(sum(line) == Q(1, 8) for line in law)
        assert sum(law[i][i] for i in range(8)) == Q(d, 8)
        assert sum(law[i][j]*disjoint[i][j] for i,j in product(range(8), repeat=2)) == Q(8-d, 112)
        atoms += 64
    return atoms, 49*64


def list_oracle():
    rng = Random(18430)
    frames_ = tuple(balanced_frames())
    assert len(set(frames_)) == 2520 and all(Counter(f) == dict.fromkeys(range(4), 2) for f in frames_)
    cases = 0
    for n, m in ((1, 5), (3, 4), (4, 3)):
        table = [bytes(rng.randrange(16) for _ in range(m)) for _ in range(n)]
        for i in range(n):
            words = sampled_eight_state_list(table, (i, i, i))
            for c in range(n+m):
                assert Counter(w[c] for w in words) == dict.fromkeys(range(4), 2)
            assert coincidence_count(table, words) == 0
            cases += 1
        exact = learn_eight_states(table[:1], 1, rng)
        assert coincidence_count(table[:1], exact) == 0
    return len(frames_), cases


def fractional_states():
    rng = Random(139981)
    checked = 0
    for support in (1, 4, 7, 8):
        for proximity in (0, 1, 5, 19, 50):
            weights = [rng.randrange(1, 100) for _ in range(support)]
            weights = [Q(x, sum(weights)) for x in weights]
            mixed = [[Q(0)]*4 for _ in range(7)]
            nu = [Q(0)]*8
            total = Q(0)
            for weight in weights:
                center = rng.randrange(8)
                laws = []
                for _ in range(2):
                    side = []
                    for edges in MATCHINGS:
                        residual = [rng.randrange(1, 50) for _ in edges]
                        counts = [Q(proximity*z, 100*sum(residual))+
                                  Q(100-proximity, 100)*int(bool(e & 1 << center))
                                  for z, e in zip(residual, edges)]
                        side.append(counts)
                    laws.append(side)
                bad = sum(laws[0][a][x]*laws[1][b][y]
                          for a, b, x, y in product(range(7), range(7), range(4), range(4))
                          if not MATCHINGS[a][x] & MATCHINGS[b][y])
                modal = [(edges[max(range(4), key=probs.__getitem__)])
                         for side in laws for edges, probs in zip(MATCHINGS, side)]
                if 3*bad < 1:
                    u = next(v for v in range(8) if all(e & 1 << v for e in modal))
                else:
                    u = 0
                nu[u] += weight
                for a, edge in enumerate(MATCHINGS):
                    for x, e in enumerate(edge):
                        mixed[a][x] += weight*laws[0][a][x]
                    assert 1-sum(p for p, e in zip(laws[0][a], edge) if e & 1 << u) <= 3*bad
                total += weight*bad
            for a, edge in enumerate(MATCHINGS):
                for x, e in enumerate(edge):
                    assert abs(mixed[a][x]-sum(p for v, p in enumerate(nu) if e & 1 << v)) <= 3*total
                    checked += 1
    return checked


def affine_calibration():
    """Use a single raw nomination per address and exact dependencies over F_11^2."""
    rng = Random(2703)
    directions = [(i, j) for i, j in product(range(11), repeat=2) if (i, j) != (0, 0)]
    coordinates = [(h, u) for h in range(7) for u in directions]
    left = coordinates.copy()
    right = coordinates.copy()
    rng.shuffle(left)
    rng.shuffle(right)
    a = frames([h for h, _ in left], rng)
    b = frames([h for h, _ in right], rng)
    table = []
    addresses = len(left)*len(right)
    neutral_quartets = int((1-ALPHA)*addresses/4)
    assert 4*neutral_quartets == (1-ALPHA)*addresses
    for i, (h, (r, s)) in enumerate(left):
        frame = a[i]
        old = next(x for x, e in enumerate(frame) if e & 128)
        other = [x for x in range(4) if x != old]
        remaining = 0
        line = bytearray()
        off_plant = {}
        for j, (k, (v, w)) in enumerate(right):
            dest = b[j]
            eligible = [y for y, e in enumerate(dest) if not (e & frame[old])]
            code = (r*v+s*w) % 11
            if 1 <= code <= len(eligible):
                x, y = old, eligible[code-1]
            else:
                x = other[remaining % 3]
                remaining += 1
                y = rng.choice([z for z in range(4) if not (frame[x] & dest[z])])
                off_plant.setdefault((k, x), []).append(j)
            line.append(4*x+y)
        quartets = []
        for (k, x), group in off_plant.items():
            rng.shuffle(group)
            quartets.extend((k, x, group[p:p+4]) for p in range(0, len(group)-3, 4))
        count = (i+1)*neutral_quartets//len(left)-i*neutral_quartets//len(left)
        for k, x, group in rng.sample(quartets, count):
            for j, edge in zip(group, rng.sample(MATCHINGS[k], 4)):
                line[j] = 4*x+b[j].index(edge)
        assert Counter(t >> 2 for t in line) == {x: 165 if x == old else 225 for x in range(4)}
        table.append(bytes(line))
    states = next(recover_states(table))
    original = tuple(sorted(tuple(next(x for x, e in enumerate(frame) if e & 1 << u)
                                  for frame in a+b) for u in range(8)))
    assert states == original
    cost = Q(coincidence_count(table, states), 8*addresses)
    assert cost == (1-ALPHA)/16
    changed = 0
    edited = []
    for i, line in enumerate(table):
        new = bytearray(line)
        for j, letter in enumerate(line):
            if changed == addresses//1024:
                break
            e = a[i][letter >> 2]
            if left[i][0] == right[j][0] and not e & 128 and not e & b[j][letter & 3]:
                new[j] = 4*(letter >> 2)+b[j].index(e)
                changed += 1
        edited.append(bytes(new))
    assert changed == addresses//1024
    after = Q(coincidence_count(edited, states), 8*addresses)
    assert after == cost+Q(changed, 4*addresses)
    read = next(recover_states(edited))
    assert coincidence_count(edited, read) <= coincidence_count(edited, states)
    assert H0-FOUR_SITE+16*FOUR_SITE*after < Q(3, 32)
    return len(left), len(right), addresses, 8*(len(left)+len(right)), 4*neutral_quartets, cost, changed, after


def printed_controls():
    rng = Random(37140)
    rows, latent = native_example(31, 7, 31, 768)
    source = SingleContactSource(rows)
    table = corner_table(source.game)
    assert {len(s) for s in source.model.sites.values()} == {2, 3}
    assert sorted((source.game.n, source.game.m)) == [7, 31]
    assert all(len(line) == source.game.m for line in table)
    output = []
    for decorated in (False, True):
        _, _, blocks = print_native(rows, decorated)
        hidden, _ = transformed([r for block in blocks for r in block], rng)
        score, word, mean = eight_state_word(hidden, rng)
        assert score == literal_score(hidden, word) and mean < Q(3, 32)
        output.append((score, len(hidden), float(mean)))
    return latent, output


if __name__ == "__main__":
    print("mixed cells, planted Gram entries, seven matching choices, supports and bounds", population(), flush=True)
    print("left profiles, minimum nonzero price in twenty-fourths, minimizing profiles", minimum_positive_conflict(), flush=True)
    print("exact quantum word outcomes and edge comparisons", discrimination(), flush=True)
    print("local balanced frames and dense list responses", list_oracle(), flush=True)
    print("conditional private-coin marginal comparisons", fractional_states(), flush=True)
    print("observed corners and exactly recovered hidden frame entries", affine_calibration(), flush=True)
    print("noisy signed source, shuffled native losses and list means", printed_controls(), flush=True)
