"""Check the compressed outer walk, signed cuts, and complete words on two native printers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, perm
from random import Random

from charged_quartet_cuts_on_expanding_sat_sources import (
    closest_numbered_word, closest_scope_choices, compressed_cut_floor, incidence_double,
    majority_word, signed_bank_weights, signed_cut_cost, transversal_triples,
)
from check_original_sat_bits_in_repeated_bank_signatures import repeated_tables
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import literal_score
from connected_five_clause_folded_sat_fixture import marked_counts
from high_girth_tables_for_balanced_pivot_sources import ordinary_rows, optimal_word
from numbering_and_sibling_pairs_on_both_native_sat_printers import record_from_native
from recovering_original_clauses_from_repeated_query_evaluations import recover_original
from replaying_cut_orientations_on_the_numbered_folded_quotient import (
    bank_counts, complete_literal_word, price_orientations, quartet_loss,
)


def incident(rows):
    adjacent = defaultdict(list)
    pairs = []
    for c, row in enumerate(rows):
        assert len(set(row)) == 3
        pairs.extend(combinations(sorted(row), 2))
        for v in row:
            adjacent[v].append(c)
    assert len(set(pairs)) == len(pairs)
    assert all(len(choices) == 5 for choices in adjacent.values())
    reached, pending = {0}, [0]
    while pending:
        c = pending.pop()
        for v in rows[c]:
            for j in adjacent[v]:
                if j not in reached:
                    reached.add(j)
                    pending.append(j)
    assert len(reached) == len(rows)
    return adjacent


def positive_pivots(rows, switches):
    """Certify 58I - 5 S^T S positive definite by its exact leading minors."""
    n = 1+max(map(max, rows))
    matrix = [[58*int(i == j) for j in range(n)] for i in range(n)]
    for scope, pattern in zip(rows, switches, strict=True):
        for x, a in zip(scope, pattern):
            for y, b in zip(scope, pattern):
                matrix[x][y] -= 5*(1 if a == b else -1)
    previous = 1
    for i in range(n):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i+1, n):
            for k in range(j, n):
                value, remainder = divmod(pivot*matrix[j][k]-matrix[j][i]*matrix[i][k], previous)
                assert remainder == 0
                matrix[j][k] = matrix[k][j] = value
        previous = pivot
    return n


def certified_sources():
    rows = transversal_triples()
    adjacent = incident(rows)
    for v, w in product(adjacent, repeat=2):
        assert len(set(adjacent[v]) & set(adjacent[w])) == (5 if v == w else int(v//5 != w//5))
    levels = [rows]
    rng = Random(823043)
    minors = 0
    for _ in range(4):
        switches = tuple(tuple(rng.randrange(2) for _ in scope) for scope in rows)
        minors += positive_pivots(rows, switches)
        rows = incidence_double(rows, switches)
        incident(rows)
        levels.append(rows)
    return levels, minors


def exact_walk(rows):
    adjacent = incident(rows)
    weights = [Counter() for _ in rows]
    for choices in adjacent.values():
        for c, other in product(choices, repeat=2):
            weights[c][other] += 1
    for c, row in enumerate(rows):
        assert sum(weights[c].values()) == 15
        assert all(weights[c][d] == len(set(row) & set(other)) for d, other in enumerate(rows))
    return weights


def weighted_bank_return(rows, flipped):
    """Sum all ordered 15+15 tuples and index injections without expanding them."""
    raw = [int(i % 3 != 0) for i in range(1+max(map(max, rows)))]
    choices = incident(rows)
    atoms = {}
    for v, clauses in choices.items():
        for f in range(4):
            by_clause = {}
            for c in clauses:
                sign = (1-raw[v]) ^ (c in flipped)
                k = rows[c].index(v)
                forced = sum((not (f >> ((label >> k & 1) ^ sign) & 1)) << (label-1)
                             for label in range(1, 8))
                weights = Counter({d: 8**forced.bit_count()*7**(7-d.bit_count())
                                   for d in range(128) if d & forced == forced})
                assert weights.total() == 8**7
                weights.pop(0, None)
                weights.pop(127, None)
                by_clause[c] = weights
            atoms[v, f] = by_clause
    observed = {}
    trimmed = 0
    for v in choices:
        for f in (0, 2):
            arms = [atoms[v, t] for t in (f, 3 ^ f)]
            lengths = [sum(w.total() for w in arm.values()) for arm in arms]
            low = min(lengths)
            if not low:
                assert f == 0
                continue
            for j, arm in enumerate(arms):
                extra = lengths[j]-low
                trimmed += extra
                # Trim complete orbits of the 128 first right tables. Keep each
                # positive proper difference. Both right marginals stay uniform.
                for w in arm.values():
                    for d in sorted(w):
                        take = min(extra, w[d]-1)
                        w[d] -= take
                        extra -= take
                assert not extra
            # The first truth table has 128 equiprobable choices in every cell.
            observed[v] = [{c: 128*w.total() for c, w in arm.items()} for arm in arms]
    total_rows = sum(sum(arm.values()) for pair in observed.values() for arm in pair)
    rep_num = 100*total_rows**29
    same = mass = direct = all_pairs = 0
    for a, b in observed.values():
        k = sum(a.values())
        assert k == sum(b.values())
        repeat = (rep_num+k**29-1)//k**29
        other_positions = k**28
        same += repeat*other_positions*sum(a[c]*b[c] for c in a)
        mass += repeat*k**30
        for c, per_a in a.items():
            for d, per_b in b.items():
                address_mass = 225*repeat*other_positions*per_a*per_b
                direct += address_mass*(c != d)
                all_pairs += address_mass
    assert F(direct, all_pairs) == 1-F(same, mass)
    return F(direct, all_pairs), trimmed, len(atoms)


def balanced_index_bound():
    counts = [comb(15, j)*3**(15-j) for j in range(16)]
    mu = F(sum(min(i,j)*a*b for i,a in enumerate(counts) for j,b in enumerate(counts)), 4**30)
    assert mu == sum(F(sum(counts[t:])**2, 4**30) for t in range(1, 16))
    K = 2**42
    error = F(1, 2**40)
    # A fair table has mean absolute imbalance at most 1/(2 sqrt K).
    delta = F(1, 2*(2**21)) + F(1, 50000) + F(2, 100000)
    lower = (1-error)*(mu-60*delta-F(15*comb(60, 2), K))
    assert lower > F(45,16)+F(1,500)
    return float(mu), float(lower)


def without_replacement_native_prices():
    """All sixty slots use one balanced index pattern, with distinct folded names allowed."""
    results = []
    for phases in ([(0, 0)]*30, [(i % 2, (i//2) % 2) for i in range(30)]):
        table = Counter({(0, 0, 0): 1})
        for j, (a, b) in enumerate(phases):
            update = Counter()
            for (ones, pos, neg), count in table.items():
                for x, y in product(range(2), repeat=2):
                    critical = (x == a and y == b)
                    update[ones+x+y, pos+int(j < 15 and critical), neg+int(j >= 15 and critical)] += count
            table = update
        assert table.total() == 2**60
        costs = Counter()
        for (ones, pos, neg), count in table.items():
            costs[ones] += count*min(pos, neg)
        fair = F(sum(costs.values()), 2**60)
        prices = []
        for indices in (60, 128, 4096, 2**42):
            weights = [perm(indices//2, j)*perm(indices//2, 60-j) for j in range(61)]
            assert sum(comb(60,j)*w for j,w in enumerate(weights)) == perm(indices,60)
            price = F(sum(costs[j]*w for j,w in enumerate(weights)), perm(indices,60))
            assert abs(price-fair) <= F(15*comb(60,2), indices)
            prices.append(price)
        assert prices[-1] > F(45, 16)
        results.append(tuple(map(float, prices)))
    assert results[0][0] < 45/16
    return results


def shadow_checks():
    rows = transversal_triples()
    walk = exact_walk(rows)
    m = len(rows)
    rng = Random(7081)
    tests = 0
    for width in (1, 2, 3, 5, 9):
        for _ in range(6):
            marks = [list(range(m)) for _ in range(2)]
            for names in marks:
                rng.shuffle(names)
            partitions = []
            for c, d in product(range(m), repeat=2):
                # Two mask labels at every question. Their two translated grids have
                # overlapping coordinate shadows, including when their piece names agree.
                partitions.append(Counter([(marks[0][c]//width, marks[1][d]//width),
                                           ((marks[0][c]+1) % m//width, marks[1][d]//width)]))
            hold = sum(weights1*weights2*count*partitions[e*m+f][piece]
                       for c, d in product(range(m), repeat=2)
                       for e, weights1 in walk[c].items() for f, weights2 in walk[d].items()
                       for piece, count in partitions[c*m+d].items())
            mass = F(hold, 4*m*m*15*15)
            box_bound = (F(1, 3)+F(2*(width+1), 3*m))*(F(1, 3)+F(2*width, 3*m))
            assert mass <= box_bound
            tests += 1
    diag = F(sum(row[c] for c, row in enumerate(walk)), 15*m)
    assert diag == F(1, 5) and diag != F(1, m)
    return tests, diag


def all_partitions(sites):
    if not sites:
        yield ()
        return
    head, *tail = sites
    for rest in all_partitions(tail):
        yield ((head,), *rest)
        for i, piece in enumerate(rest):
            yield (*rest[:i], (head, *piece), *rest[i+1:])


def finite_prices():
    rng = Random(11958)
    counts = {scope: Counter({0: rng.randrange(7), 1: rng.randrange(9)})
              for scope in combinations(range(8), 4)}
    word = {v: rng.randrange(2) for v in range(8)}
    tests = 0
    for parts in all_partitions(tuple(range(8))):
        total, cut, even = signed_cut_cost(counts, parts)
        uncut = sum(weights.total() for scope, weights in counts.items()
                    if any(set(scope) <= set(part) for part in parts))
        assert cut == total-uncut
        result = price_orientations(counts, parts, word)
        assert even == result.fixed_crossing_mass and cut-even == result.mobile_mass
        tests += 1
    return tests


def reconstructed_old_word(rows, flipped=()):
    n = 1+max(map(max, rows))
    rng = Random(9804)
    planted = [rng.randrange(2) for _ in range(n)]
    rules = [(row, {sum((1-planted[v]) << k for k, v in enumerate(row)) ^ (7 if i in flipped else 0)})
             for i, row in enumerate(rows)]
    size, relations, union, actual, tables = repeated_tables(rules)
    original = recover_original(relations, union)
    result = majority_word(original.clauses)
    assert literal_score(original.clauses, result) == 2*len(flipped)
    choices = closest_scope_choices(original, relations, result)
    if not flipped:
        assert original.original_word(choices) == result
    assert len(original.clauses) == 2*len(rows)
    for label, (selection, lookup) in zip(choices, tables):
        target = tuple(sum(planted[v] << k for k, v in enumerate(scope)) for scope, _ in selection)
        edits = sum((a ^ b).bit_count() for a, b in zip(lookup[label], target))
        assert edits == sum(t in holes for t, (_, holes) in zip(target, selection))
    # The decoder works in its own gauges. Only its test oracle has this lookup.
    decoded = {}
    for bank, lit in original.bank_literals.items():
        site, phase = actual[bank]
        bit = result[abs(lit)] ^ (lit < 0) ^ phase
        assert decoded.setdefault(site, bit) == bit
    assert size == n and all(decoded[i] == planted[i % n] for i in range(2*n))
    return [decoded[i] for i in range(n)], len(relations), sum(map(len, union))


def channel_frames(rows, raw, u, nstars, seed, flipped):
    """Finite supported draws. Each opposite bank uses the same designated variables."""
    rng = Random(seed)
    adjacent = incident(rows)
    labels = tuple(product(range(1, 8), repeat=u))
    length = len(labels)
    universe = (1 << length)-1
    columns = [[sum(((value[axis] >> j) & 1) << i for i, value in enumerate(labels))
                for j in range(3)] for axis in range(u)]
    names, exterior, charts = {}, {}, defaultdict(set)
    frames = []
    pivot_bits = []
    true_tests = redraws = 0
    for _ in range(nstars):
        variables = [rng.choice(tuple(adjacent)) for _ in range(u)]
        # One representative per nonconstant folded left table.
        f = 2*rng.randrange(1, 1 << ((1 << u)-1))
        indices = rng.sample(range(67), 60)
        frame = []
        left_label = sum(raw[v] << k for k, v in enumerate(variables))
        left_value = f >> left_label & 1
        for r in range(30):
            bank = r//15
            while True:
                chart = tuple(rng.choice(adjacent[v]) for v in variables)
                bits = [columns[k][rows[c].index(v)] ^ (0 if raw[v] ^ (c in flipped) else universe)
                        for k, (c, v) in enumerate(zip(chart, variables))]
                forced = 0
                for value in range(1 << u):
                    if ((f >> value) & 1) == bank:
                        cell = universe
                        for k, bit in enumerate(bits):
                            cell &= bit if value >> k & 1 else universe ^ bit
                        forced |= cell
                optional = rng.getrandbits(length) & rng.getrandbits(length) & rng.getrandbits(length)
                change = forced | optional
                if change not in (0, universe):
                    break
                redraws += 1
            a = rng.getrandbits(length)
            b = a ^ change
            repaired = 0
            read_left = 0
            for k, (c, v) in enumerate(zip(chart, variables)):
                # A reversed clause has its first old coordinate repaired.
                repaired = 7*repaired+(0 if c in flipped else 6)
                read_left |= (raw[v] ^ (c in flipped and v == rows[c][0])) << k
            true_f = f >> read_left & 1
            assert ((forced >> repaired) & 1) == (true_f == bank)
            assert (true_f ^ bank) or ((a ^ b) >> repaired & 1)
            for j, mask in enumerate((a, b)):
                folded = min(mask, universe ^ mask)
                key = chart, folded, indices[2*r+j]
                site = names.setdefault(key, len(names)+1)
                charts[chart].add(site)
                honest = folded >> repaired & 1
                # Use an independent site gauge so the default is a genuine control.
                if site not in exterior:
                    exterior[site] = rng.randrange(2)
                sign = (mask != folded) ^ honest ^ exterior[site]
                frame.append(-site if sign else site)
                assert (exterior[site] ^ sign) == (mask >> repaired & 1)
                true_tests += 1
        assert len(set(map(abs, frame))) == 60
        frames.extend((tuple(frame), tuple(-x for x in frame)))
        pivot_bits.extend((left_value, left_value))
    return frames, exterior, tuple(charts.values()), pivot_bits, true_tests, redraws


def native_checks(rows, raw, u, nstars, flipped=()):
    frames, exterior, parts, pivot_bits, edges, redraws = channel_frames(rows, raw, u, nstars, 1040+u, flipped)
    old = ordinary_rows(tuple((j, frame) for j, frame in enumerate(frames) for _ in range(2)))
    stars = {abs(old[k][0]): old[k:k+30] for k in range(0, len(old), 30)}
    coord = {v: (v, 0) for v in exterior}
    full = bank_counts(stars, coord, True)
    cyclic = bank_counts(stars, coord, False)
    inventory = [(frame, 1) for frame in frames]
    assert marked_counts(inventory, 2) == cyclic
    assert marked_counts(inventory, 450) == full
    size, cut, even = signed_cut_cost(full, parts)
    assert even == cut and 3*size < 5*cut
    csize, ccut, ceven = signed_cut_cost(cyclic, parts)
    assert ccut == ceven and len(stars) == csize
    switched = {v: exterior[v] ^ (i % 2) for i, part in enumerate(parts) for v in part}
    assert quartet_loss(full, exterior) == quartet_loss(full, switched)
    assert sum(signed_bank_weights(old).values()) == len(stars)
    default = optimal_word(old, dict.fromkeys(exterior, 0))
    default_cost = literal_score(old, default)
    assert default_cost > 0
    ref = dict(zip(stars, (b for b in pivot_bits for _ in range(2))))
    reference_cost = literal_score(old, exterior | ref)
    for flip in (0, 1):
        score = literal_score(old, optimal_word(old, {v: b ^ flip for v, b in exterior.items()}))
        assert score <= reference_cost < 3*len(old)/32
    assert bool(reference_cost) == bool(flipped)
    costs = []
    for decorated in (False, True):
        _, _, blocks = print_native(old, decorated)
        printed = [tuple(reversed(clause)) for block in blocks for clause in block]
        Random(700+u).shuffle(printed)
        parsed, mode = record_from_native(printed)
        assert parsed.rows == tuple(old) and mode == decorated
        identity = {abs(lit): abs(lit) for clause in printed for lit in clause}
        raw_costs = []
        for flip in (0, 1):
            word, cost = complete_literal_word(printed, old, mode, identity, stars,
                                               {v: b ^ flip for v, b in exterior.items()})
            assert cost == literal_score(printed, word) <= reference_cost
            raw_costs.append(cost)
        if u == 4 and not flipped:
            found, cost = closest_numbered_word(printed)
            assert cost == literal_score(printed, found) == 0
        costs.append((len(printed), raw_costs))
    return u, (size, cut, csize, ccut), (len(parts), edges, redraws), (default_cost, reference_cost, costs)


def nearest_site_expectations(rows, old, flipped):
    differences = Counter()
    for i, row in enumerate(rows):
        for k, v in enumerate(row):
            differences[old[v], old[v] ^ (i in flipped and k == 0)] += 1
    cells = 0
    for u in (1, 2, 3):
        total = losses = 0
        for seq in product(differences, repeat=u):
            x = sum(a << k for k, (a, _) in enumerate(seq))
            y = sum(b << k for k, (_, b) in enumerate(seq))
            paths = 1
            for atom in seq:
                paths *= differences[atom]
            for f in range(1 << (1 << u)):
                for g, coin in product(range(2), range(8)):
                    fx, fy = f >> x & 1, f >> y & 1
                    other = g ^ (not fy or coin == 0)
                    losses += paths*int(not (fx or g or other))
                    total += paths
                    cells += 1
        expected = (1-(1-F(len(flipped), 3*len(rows)))**u)*F(7, 64)
        assert F(losses, total) == expected
    return cells


if __name__ == "__main__":
    levels, minors = certified_sources()
    path_checks = sum(len(row) for rows in levels for row in exact_walk(rows))
    print("linear degree-five clause counts", [len(rows) for rows in levels],
          "exact positive leading minors", minors, "nonzero outer transitions", path_checks)
    print("two-coordinate fractional-mask partitions and direct return", shadow_checks())
    for flips in (set(), {0, 6, 12, 18}):
        ratio, trim, cells = weighted_bank_return(levels[0], flips)
        assert (ratio == F(4, 5)) == (not flips)
        print("complete one-round tuple cut", float(ratio), "trim units", trim, "signed banks", cells)
    print("literal signed all-partition prices", finite_prices())
    print("optimized fair loss and stable edited lower per pivot", balanced_index_bound())
    print("literal finite-index optimal costs for two sign patterns", without_replacement_native_prices())
    rho = F(77713, 100000)
    assert (15*rho-6)**2 > 32
    e = F(1, 1 << 40)
    error = 5*(3*e+5*e/(1-e))+F(6, 1 << 42)+4*e
    finite = compressed_cut_floor(10000, 100, 4, rho, error)
    assert error < F(1, 10**9) and finite/2 > F(137, 440)
    print("rational charge floor at one percent of clauses", float(finite), "TV", float(error))
    assigned, charts, labels = reconstructed_old_word(levels[0])
    print("complete two-round relations", charts, "local label vectors", labels,
          "signed old literal word", len(assigned))
    for u, size in ((1, 40), (4, 24)):
        print("supported full/cyclic/native controls", native_checks(levels[0], assigned, u, size))
    switched = {0, 6, 12, 18}
    assert len({v for c in switched for v in levels[0][c]}) == 3*len(switched)
    patched, charts, labels = reconstructed_old_word(levels[0], switched)
    assert patched == assigned
    print("switched charts", charts, labels, "exact nearest-site channel cells",
          nearest_site_expectations(levels[0], patched, switched))
    print("switched supported native scores", native_checks(levels[0], patched, 4, 24, switched))
