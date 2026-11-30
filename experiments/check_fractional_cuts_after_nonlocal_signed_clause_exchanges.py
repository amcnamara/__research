"""Exact fractional clocks, old-to-bank mass, and native words after nonlocal exchanges."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from random import Random

from check_measured_cuts_on_connected_signed_sat_prints import literal_frame_costs
from check_sat_loss_at_five_row_junctions import print_native
from connected_five_clause_folded_sat_fixture import marked_counts, numbered_rows
from fractional_pieces_on_contaminated_numbered_sat_quotients import (
    Packing, first_hit_partition, fit_fractional_quartets, fractional_numbered_pair,
    fractional_packing, piece_menu,
)
from gaussian_witnesses_on_signed_ordinary_triples import loss
from nonlocal_five_clause_exchanges_on_a_stub_expander import exchange_inventory, exchanged_source
from replaying_cut_orientations_on_the_numbered_folded_quotient import complete_literal_word


def verify_duality(values, packing, mass):
    prices = packing.dual
    assert all(value >= 0 for value in prices.values())
    for part, weight in values.items():
        assert sum(prices.get(v, 0) for v in part) >= weight
    loads = Counter()
    for part, rate in packing.weights.items():
        assert part in values and rate > 0
        for site in part:
            loads[site] += rate
    assert max(loads.values(), default=0) <= 1
    assert packing.upper == sum(prices.values())
    assert packing.preserved == sum(values[s]*rate for s, rate in packing.weights.items())
    assert 0 <= packing.upper - packing.preserved <= F(mass, 1024)


def clock_tree(row_weights, packing):
    """Integrate the entire next productive clock recursively, without using the row formula."""
    vertices = frozenset(v for s in row_weights for v in s)
    rates = packing.weights.copy()
    for v in vertices:
        free = 1 - sum(rate for s, rate in packing.weights.items() if v in s)
        if free:
            part = frozenset((v,))
            rates[part] = rates.get(part, 0) + free

    @cache
    def cost(remaining):
        if not remaining:
            return F()
        total = mass = F()
        for part, rate in rates.items():
            if remaining.isdisjoint(part):
                continue
            cross = sum(w for e, w in row_weights.items() if e <= remaining and
                        not e.isdisjoint(part) and not e <= part)
            total += rate*(cross + cost(remaining-part))
            mass += rate
        return total/mass
    return cost(vertices)


def fractional_controls():
    rows = {frozenset(s): 1 for s in combinations(range(5), 4)}
    for solver in (False, True):
        point = fractional_packing(rows, rows, use_solver=solver)
        verify_duality(rows, point, 5)
        assert point.upper == point.preserved == F(5, 4)
        parts, expected = first_hit_partition(rows, point)
        assert expected == 4 == clock_tree(rows, point)
        assert sum(w for e,w in rows.items() if not any(e <= s for s in parts)) == 4
    rng = Random(3849)
    signed_words = 0
    for j in range(40):
        n = 5+j%5
        possible = list(combinations(range(n), 4))
        tables = rng.sample(possible, min(4+j%11, len(possible)))
        counts = {s: {b: rng.randrange(1, 8) for b in (0, 1)} for s in tables}
        weights = {frozenset(s): sum(w.values()) for s,w in counts.items()}
        mass = sum(weights.values())
        limit = 4+j%3
        menu, _ = piece_menu(counts, limit)
        fit, point, expected = fit_fractional_quartets(counts, limit)
        verify_duality(menu, point, mass)
        assert expected == clock_tree(weights, point)
        deficit = 1-point.preserved/mass
        assert fit.cut_weight <= expected <= mass*4*deficit/(1+3*deficit)
        def score(bits):
            return sum(w[1^(sum((bits >> v) & 1 for v in s) % 2)] for s,w in counts.items())
        exact = min(score(bits) for bits in range(1 << n))
        found = score(sum(bit << v for v, bit in fit.word.items()))
        assert found == fit.measured_loss <= exact+fit.cut_weight
        signed_words += 1 << n
    edge = frozenset(range(4))
    for i in range(18):
        rate = F(i, 17)
        point = Packing({edge: rate} if rate else {}, rate, rate, {})
        _, expected = first_hit_partition({edge: 1}, point)
        assert expected == clock_tree({edge: 1}, point) == 4*(1-rate)/(4-3*rate)
    return signed_words


def trimmed_banks():
    """Merge chart provenance, randomly remove proper atoms and trim either end of a bank."""
    rng = Random(44501)
    addresses = 0
    rho, eta = F(1, 64), F(1, 100)
    for _ in range(384):
        original = deleted = reference = 0
        banks = []
        for _ in range(1+rng.randrange(4)):
            n = rng.randrange(6, 38)
            dirty = rng.randrange(n+1)
            p = F(dirty, n)
            original += 2*n
            reference += 2*n*(2*p-p*p)
            sides = []
            for sign in (0, 1):
                # The first dirty observations may coincide with an otherwise clean label.
                records = [(i < dirty, rng.randrange(9)) for i in range(n)]
                labels = {label for bad, label in records if not bad}
                collided = rng.sample(range(n), rng.randrange(1+n//5))
                deleted += len(collided)
                proper = Counter(label for i, (_, label) in enumerate(records) if i not in collided)
                items = [(label not in labels, count*(64+rng.choice((-1, 0, 1))))
                         for label, count in proper.items()]
                rng.shuffle(items)
                sides.append(items)
            k = min(sum(w for _,w in side) for side in sides)
            bad_counts = []
            for side in sides:
                left = k
                bad = 0
                for wrong, w in side:
                    kept = min(left, w)
                    if wrong:
                        bad += kept
                    left -= kept
                assert left == 0
                bad_counts.append(bad)
            a,b = bad_counts
            banks.append((k, F(a+b,k)-F(a*b,k*k)))
        q = F(deleted, original)
        den = 2*sum(k for k,_ in banks)
        assert F(den, 64*original) >= (1-rho)*(1-2*q)
        scale = den**29*100
        weights = [((scale+k**29-1)//k**29)*k**30 for k,_ in banks]
        actual = sum(w*p for w,(_,p) in zip(weights,banks))/sum(weights)
        ceiling = (1+eta)*(1+rho)*F(reference,original)/((1-rho)*(1-2*q))
        assert actual <= ceiling
        for _ in range(3):
            left = [rng.randrange(2) for _ in range(15)]
            right = [rng.randrange(2) for _ in range(15)]
            period = [a | b for a in left for b in right]
            start, length = rng.randrange(225), rng.randrange(1, 1100)
            observed = sum(period[(start+j)%225] for j in range(length))
            assert observed <= ((length+224)//225)*sum(period)
            assert observed >= (length//225)*sum(period)
            addresses += length
    return 384, addresses


def spectral_control(adjacent):
    """Positive leading minors of 16 n L + 16 J - n I certify lambda_2(L) > 1/16."""
    n = len(adjacent)
    matrix = [[16 + n*((47 if i == j else 0) -16*int(j in adjacent[i]))
               for j in range(n)] for i in range(n)]
    previous = 1
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            for k in range(j, n):
                entry = pivot*matrix[j][k]-matrix[j][i]*matrix[i][k]
                value, remainder = divmod(entry, previous)
                assert remainder == 0
                matrix[j][k] = matrix[k][j] = value
        previous = pivot
    return n


def old_sources():
    result = []
    for side in (1, 2, 3, 5):
        source = exchanged_source(side, 64, old_gauge=301)
        rows = source.rows
        assert len(set(rows)) == len(rows)
        assert {i for i, pair in enumerate(zip(source.original, rows)) if pair[0] != pair[1]} == source.changed
        assert set(Counter(abs(v) for row in rows for v in row).values()) == {5}
        assert all(len(set(map(abs, row))) == 3 for row in rows)
        assert loss(rows, source.witness) == 0
        constant = loss(rows, dict.fromkeys(source.witness, 1))
        assert constant > 0
        incidences = Counter(abs(v) for i in source.changed for v in rows[i])
        theta = F(len(source.changed), len(rows))
        assert set(incidences.values()) == {2} and theta == F(1,160)
        mean_square = sum((1-F(incidences[v], 5))**2 for v in source.witness)/len(source.witness)
        assert 1-mean_square == F(8,5)*theta
        rot, matching = source.permutations
        n = len(rot)
        graph = [set() for _ in range(n)]
        for i in range(n):
            for j in (rot[i], matching[i]):
                assert i != j
                graph[i].add(j)
                graph[j].add(i)
        reached, pending = {0}, [0]
        while pending:
            new = graph[pending.pop()] - reached
            reached.update(new)
            pending.extend(new)
        assert len(reached) == n and all(len(s) == 3 for s in graph)
        minors = spectral_control(graph) if n <= 72 else 0
        result.append((side, n, len(rows), len(source.changed), constant, minors))
    return result


def measured_links(source, inventory, counts):
    """Trace one actual same-index endpoint per pure domain along the measured cubic graph."""
    frames = iter(frame for frame,_ in inventory[::2])
    pure, links, priced = {}, set(), set()
    for r in range(len(source.active)):
        pure_name = abs(next(frames)[0])
        assert pure.setdefault(r, pure_name) == pure_name
        if r == 0:
            next(frames)
            next(frames)
        for j, permutation in enumerate(source.permutations):
            dest = permutation[r]
            first, second = next(frames), next(frames)
            assert abs(first[30]) == abs(second[30])
            assert abs(first[0]) == pure[r]
            assert pure.setdefault(dest, abs(second[0])) == abs(second[0])
            if j == 1 and dest < r:
                continue
            links.add(tuple(sorted((r,dest))))
            for frame in (first, second):
                scope = tuple(sorted(map(abs, (*frame[:2], *frame[30:32]))))
                assert scope not in priced and counts[scope].total() >= 4
                priced.add(scope)
    assert next(frames, None) is None
    assert len(set(pure.values())) == len(source.active)
    assert len(priced) == 2*len(links) == 3*len(pure)
    return len(links), min(counts[s].total() for s in priced)


def weighted_native_packets():
    results = []
    for side, goal in ((1, (1413000, 30592, 9060, 34650)), (2, (5646600, 116992, 30660, 114750))):
        source = exchanged_source(side, 64, old_gauge=301)
        inventory = exchange_inventory(source)
        counts = marked_counts(inventory, 450)
        mass = sum(w.total() for w in counts.values())
        links = measured_links(source, inventory, counts)
        limit = 3*(mass.bit_length()-1)
        fit, point, expected = fit_fractional_quartets(counts, limit)
        assert point.upper == point.preserved == mass-fit.cut_weight
        assert expected == fit.cut_weight
        costs, literal = literal_frame_costs(inventory, 450, fit.word)
        assert (mass, fit.cut_weight, fit.measured_loss, costs[0]) == goal
        assert costs[0] == costs[1] and 16*max(costs) < 45*mass
        results.append((mass, len(counts), links, len(fit.pieces), point.preserved, *goal[1:], literal))
    return results


def blind_native_pair():
    source = exchanged_source(1, 64, old_gauge=301)
    inventory = exchange_inventory(source, subset=(0, 1), heavy=3)
    raw = numbered_rows(inventory, 4)
    result = []
    for decorated in (False, True):
        _, _, blocks = print_native(raw, decorated)
        printed = [row for block in blocks for row in block]
        Random(2607).shuffle(printed)
        pair = fractional_numbered_pair(printed)
        names = {abs(v) for row in printed for v in row}
        for word, cost in zip(pair.words, pair.costs):
            assert set(word) == names and loss(printed, word) == cost
        assert pair.measured_errors == 6240 and pair.charged_deletion == 17264
        assert pair.costs == (136, 136) and 16*max(pair.costs) < 45*80
        result.append((len(printed), pair.method, pair.block_length, pair.measured_errors, pair.costs))
    return result


def incomplete_period():
    source = exchanged_source(1, 64, old_gauge=301)
    results = []
    for subset, expected in ((range(8), (336,108,9,952)), ((0,1,4,5), (144,65,5,428))):
        inventory = exchange_inventory(source, subset=subset, heavy=1)
        counts = marked_counts(inventory, 4)
        raw = numbered_rows(inventory, 4)
        pivots = len(raw)//30
        stars = {abs(raw[i][0]): raw[i:i+30] for i in range(0, len(raw), 30)}
        exterior = {abs(v) for row in raw for v in row[1:]}
        fit, point, _ = fit_fractional_quartets(counts, 3*(pivots.bit_length()-1))
        assert point.preserved == point.upper
        for decorated in (False, True):
            _, _, blocks = print_native(raw, decorated)
            printed = [row for block in blocks for row in block]
            identity = {abs(v): abs(v) for row in printed for v in row}
            costs = []
            for flip in (0, 1):
                bits = {v: fit.word.get(v, 0)^flip for v in exterior}
                word, cost = complete_literal_word(printed, raw, decorated, identity, stars, bits)
                assert set(word) == set(identity) and loss(printed, word) == cost
                costs.append(cost)
            assert (pivots, fit.cut_weight, fit.measured_loss, costs[0]) == expected
            assert costs[0] == costs[1] and 16*min(costs) >= 45*pivots
            results.append((pivots, len(printed), fit.measured_loss, tuple(costs)))
    return results


if __name__ == "__main__":
    print("Rational packing, independent clock tree, exhaustive signed assignments", fractional_controls(), flush=True)
    print("Post-trim paired-bank mass tests and actual cyclic addresses", trimmed_banks(), flush=True)
    print("Five-regular old sources, changed rows, all-one losses, exact positive minors", old_sources(), flush=True)
    print("Complete signed frame costs at both native printers", weighted_native_packets(), flush=True)
    print("Named pairs returned from shuffled literal clauses alone", blind_native_pair(), flush=True)
    print("Cyclic fits at four copies, complete native losses above threshold", incomplete_period(), flush=True)
