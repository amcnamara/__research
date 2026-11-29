"""Literal Boolean sections, localized moment constraints and source pruning controls."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random

from check_sat_loss_at_five_row_junctions import clause_weight, literal_masks, loss, print_native
from high_girth_near_parity_gap import girth


def literal_truth(word, lit):
    return ((word >> (abs(lit) - 1)) & 1) ^ (lit < 0)


def lift_word(clauses, word, decorated, anchor, parity_section):
    """Return a complete assignment in the literal printer's order, including its pads."""
    raw_count = max(abs(x) for clause in clauses for x in clause)
    paths = []
    for clause in clauses:
        u, v, w = (literal_truth(word, lit) for lit in clause)
        paths.append((0, u, 1-w if parity_section else u | v, 1))
    return assemble_paths(paths, raw_count, word, decorated, anchor)


def assemble_paths(paths, raw_count, word, decorated, anchor):
    result = word & ((1 << raw_count) - 1)
    result |= anchor << raw_count
    position = raw_count + 1
    for path in paths:
        for left, right in zip(path, path[1:]):
            result |= ((right ^ anchor) | 6) << position  # path site, r=1, z=1
            position += 3
            if decorated:
                result |= (1 ^ anchor ^ left) << position
                position += 1
        position += 1  # free closing pad fixed to zero
    return result


def local_sections():
    scored = 0
    for decorated, flip in product((False, True), range(8)):
        clause = tuple((j+1) * (-1 if (flip >> j) & 1 else 1) for j in range(3))
        _, _, blocks = print_native([clause], decorated)
        masks = literal_masks(blocks[0])
        for source, anchor, parity in product(range(8), range(2), (False, True)):
            truth = tuple(literal_truth(source, lit) for lit in clause)
            expected = int(not any(truth) or (parity and truth == (1, 0, 1)))
            assert loss(masks, lift_word([clause], source, decorated, anchor, parity)) == expected
            scored += len(masks)

    # A Boolean affine coordinate on three unrestricted bits is constant or a signed literal.
    bits = list(product(range(2), repeat=3))
    columns = [(0,)*8, (1,)*8] + [tuple(x[j] ^ b for x in bits) for j, b in product(range(3), range(2))]
    histogram = Counter()
    for first, second, third in product(columns, repeat=3):
        covered = 0
        for i, truth in enumerate(bits[1:], 1):
            path = (0, first[i], second[i], third[i])
            covered += path[-1] == 1 and all(a or left == right for a, left, right in zip(truth, path, path[1:]))
        histogram[covered] += 1
    assert max(histogram) == 6 and sum(histogram.values()) == 512
    return scored, sum(histogram.values()), histogram[6]


def spin_maps(clauses, decorated, anchor):
    """Each physical spin is a signed old character. Masks refer to 0-based old bits."""
    count = max(abs(x) for row in clauses for x in row)
    root = (-1)**anchor
    maps = [(1 << j, 1) for j in range(count)] + [(0, root)]
    for first, _, third in clauses:
        path = ((0, root), (1 << (abs(first)-1), root * (1 if first > 0 else -1)),
                (1 << (abs(third)-1), root * (-1 if third > 0 else 1)), (0, -root))
        for left, right in zip(path, path[1:]):
            maps.extend((right, (0, -1), (0, -1)))
            if decorated:
                maps.append((left[0], -left[1]))
        maps.append((0, 1))
    return maps


def multiplied(left, right):
    return left[0] ^ right[0], left[1] * right[1]


def pulled_failure(row, maps):
    """Numerator of the printed forbidden-corner indicator after the substitution."""
    coefficients = {0: 1}
    for lit in row:
        mask, phase = maps[abs(lit) - 1]
        sign = phase if lit > 0 else -phase
        following = Counter(coefficients)
        for old, weight in coefficients.items():
            following[old ^ mask] += sign * weight
        coefficients = {k: v for k, v in following.items() if v}
    return coefficients


def petersen_blocks():
    vertices = list(combinations(range(5), 2))
    edges = [(i, j) for i, j in combinations(range(10), 2) if set(vertices[i]).isdisjoint(vertices[j])]
    return [tuple(k+1 for k, edge in enumerate(edges) if i in edge) for i in range(10)]


def signed_blocks(scopes, phases):
    clauses = []
    for scope, phase in zip(scopes, phases):
        for pattern in product(range(2), repeat=3):
            if (-1)**sum(pattern) != phase:
                clauses.append(tuple(-v if bit else v for v, bit in zip(scope, pattern)))
    return clauses


def degree_four_table(scopes, phases):
    rows = [sum(1 << (i-1) for i in row) for row in scopes]
    moments = {0: 1}
    for size in (1, 2):
        for indices in combinations(range(len(rows)), size):
            support = rows[indices[0]]
            if size == 2:
                support ^= rows[indices[1]]
            if support.bit_count() <= 4:
                assert support not in moments
                moments[support] = prod(phases[i] for i in indices)

    sites = max(map(max, scopes))
    keys = [sum(1 << j for j in subset) for size in range(3) for subset in combinations(range(sites), size)]
    label = {}
    for word in keys:
        representative = next(other for other in keys if moments.get(word ^ other, 0))
        label[word] = representative, moments[word ^ representative]
    for u, v in product(keys, repeat=2):
        a, sign = label[u]
        b, other = label[v]
        assert moments.get(u ^ v, 0) == (sign*other if a == b else 0)
    return moments, label


def microscopic_control():
    scopes = petersen_blocks()
    assert girth(scopes) == 10
    source_count = max(map(max, scopes))
    gram_indices = gram_cells = localized = native_scores = atoms = 0
    for charge in (1, -1):
        phases = [charge] + [1]*9
        clauses = signed_blocks(scopes, phases)
        masks = literal_masks(clauses)
        costs = [loss(masks, word) for word in range(1 << source_count)]
        assert min(costs) == (charge < 0) and set(v % 2 for v in costs) == {int(charge < 0)}
        moments, label = degree_four_table(scopes, phases)
        for clause in clauses:
            for truth in product(range(2), repeat=3):
                # The full truth triple must be uniform on its four odd assignments.
                source_pattern = tuple((-lit if bit else lit) for lit, bit in zip(clause, truth))
                identity = [(1 << j, 1) for j in range(source_count)]
                coeff = pulled_failure(source_pattern, identity)
                assert sum(a*moments.get(k, 0) for k, a in coeff.items()) == 2*(sum(truth) % 2)
                atoms += 1
        for decorated in (False, True):
            _, sites, blocks = print_native(clauses, decorated)
            rows = [row for block in blocks for row in block]
            native_masks = literal_masks(rows)
            for anchor in range(2):
                maps = spin_maps(clauses, decorated, anchor)
                assert len(maps) == sites
                one = (0, 1)
                pulled = {one, *maps}
                for left, right in combinations(maps, 2):
                    pulled.add(multiplied(left, right))
                gram_indices += 1 + sites + sites*(sites-1)//2
                for (u, a), (v, b) in product(pulled, repeat=2):
                    first, sign = label[u]
                    other, second_sign = label[v]
                    assert a*b*moments.get(u ^ v, 0) == (a*sign*b*second_sign if first == other else 0)
                    gram_cells += 1
                for row in rows:
                    coeff = pulled_failure(row, maps)
                    for term, sign in [one, *maps]:
                        assert sum(weight*sign*moments.get(mask ^ term, 0) for mask, weight in coeff.items()) == 0
                        localized += 1
                words = [costs.index(min(costs)), *range(0, 1 << source_count, 509)]
                for word in words:
                    exact = lift_word(clauses, word, decorated, anchor, False)
                    literal = lift_word(clauses, word, decorated, anchor, True)
                    assert loss(native_masks, exact) == costs[word]
                    for i, (mask, sign) in enumerate(maps):
                        assert (-1)**((literal >> i) & 1) == sign * (-1)**((word & mask).bit_count())
                    native_scores += len(rows)
    return 2*(1 << source_count), atoms, gram_indices, gram_cells, localized, native_scores


def loose_joins(roots, fresh, length):
    joins = []
    for start, end in zip(roots, roots[1:]):
        left = start
        for step in range(length):
            fresh += 1
            middle = fresh
            if step + 1 == length:
                right = end
            else:
                fresh += 1
                right = fresh
            joins.append((left, middle, right))
            left = right
    return joins


def retained_and_joined(rows, degree_limit, half_girth, join_length=1):
    """Drop surplus rows and short cycles, then connect used components with fresh positive ports."""
    degrees = Counter()
    bounded = []
    for index, row in enumerate(rows):
        scope = tuple(map(abs, row))
        if max(degrees[v] for v in scope) < degree_limit:
            degrees.update(scope)
            bounded.append(index)
    graph = defaultdict(set)
    surviving = []
    for index in bounded:
        scope = tuple(map(abs, rows[index]))
        conflict = False
        for start, end in combinations(scope, 2):
            reached = {start}
            for _ in range(half_girth-1):
                reached |= {v for u in reached for v in graph.get(u, ())}
            if end in reached:
                conflict = True
                break
        if not conflict:
            surviving.append(index)
            for u, v in combinations(scope, 2):
                graph[u].add(v)
                graph[v].add(u)
    unseen = set(graph)
    roots = []
    while unseen:
        root = min(unseen)
        roots.append(root)
        pending = [root]
        unseen.remove(root)
        while pending:
            new = graph[pending.pop()] & unseen
            unseen.difference_update(new)
            pending.extend(new)
    fresh = max(abs(v) for row in rows for v in row)
    joins = loose_joins(roots, fresh, join_length)
    return surviving, joins, len(rows) - len(bounded)


def cleanup_control():
    rng = Random(89173)
    cases = subsets = score_checks = 0
    for _ in range(40):
        raw = [tuple(rng.sample(range(1, 10), 3)) for _ in range(12)]
        raw += [(10, 11, 12), (13, 14, 15)]
        rows = [tuple(v if rng.randrange(2) else -v for v in row) for row in raw]
        keep, joins, degree_drops = retained_and_joined(rows, 4, 3)
        residual = [rows[i] for i in keep]
        result = residual + joins
        scopes = [tuple(map(abs, row)) for row in result]
        assert girth(scopes) > 6 and len(joins) >= 2
        assert max(Counter(v for scope in scopes for v in scope).values()) <= 6
        excess = sum(max(0, v-4) for v in Counter(v for scope in raw for v in scope).values())
        assert degree_drops <= excess
        masks = literal_masks(rows)
        joined_masks = literal_masks(result)
        for word in range(0, 1 << 15, 127):
            filled = word | sum(1 << (fresh-1) for _, fresh, _ in joins)
            value = loss(joined_masks, filled)
            assert value <= loss(masks, word) <= value + len(rows) - len(keep)
            score_checks += 1
        # The bridge expansion estimate uses only the unique fresh endpoints.
        row_masks = [sum(1 << (v-1) for v in scope) for scope in scopes]
        for selected in range(1 << len(scopes)):
            old = boundary = 0
            for i, mask in enumerate(row_masks):
                if (selected >> i) & 1:
                    boundary ^= mask
                    if i < len(keep):
                        old ^= mask
            old_count = (selected & ((1 << len(keep))-1)).bit_count()
            if 2*old.bit_count() >= old_count:
                assert 5*boundary.bit_count() >= selected.bit_count()
            subsets += 1
        cases += 1
    return cases, subsets, score_checks


def supported_parities_and_reads():
    # A sign with five free old bits gives a literal check of each cylinder's mass.
    scopes = [(1, 2, 3), (3, 4, 5), (5, 6, 7), (2, 8, 9)]
    row_masks = [sum(1 << (i-1) for i in row) for row in scopes]
    phases = [-1, 1, -1, -1]
    truth_words = [x for x in range(1 << 9) if all(
        (-1)**((x & row).bit_count()) == phase for row, phase in zip(row_masks, phases))]
    assert len(truth_words) == 32
    boundaries = []
    for selected in range(1 << len(scopes)):
        boundary = 0
        for i, row in enumerate(row_masks):
            if (selected >> i) & 1:
                boundary ^= row
        boundaries.append(boundary)
    cells = 0
    for support in range(1 << 9):
        t = support.bit_count()
        representations = [i for i, boundary in enumerate(boundaries) if not (boundary & ~support)]
        union = 0
        for selected in representations:
            union |= selected
        h = union.bit_count()
        rank = len(representations).bit_length() - 1
        assert 1 << rank == len(representations) and 3*h <= 4*t and 15*rank <= 8*t
        histogram = Counter(x & support for x in truth_words)
        assert set(histogram.values()) == {len(truth_words) // (1 << (t-rank))}
        cells += len(histogram)

    bridge_subsets = 0
    for length in (1, 4, 8, 12):
        joins = loose_joins((1, 2), 2, length)
        for selected in range(1 << length):
            fresh = {v for i, row in enumerate(joins) if (selected >> i) & 1 for v in row if v > 2}
            assert length*len(fresh) >= (2*length-1)*selected.bit_count()
            bridge_subsets += 1

    rng = Random(46017)
    positive_leaves = deterministic_queries = 0
    clauses = signed_blocks(scopes, phases)
    for decorated, anchor in product((False, True), range(2)):
        maps = spin_maps(clauses, decorated, anchor)
        physical = [lift_word(clauses, x, decorated, anchor, True) for x in truth_words]
        for _ in range(32):
            # One fixed or previously named spin and one fresh source name at each stage.
            pending = [(physical, 0)]
            leaves = 0
            while pending:
                words, seen = pending.pop()
                if seen.bit_count() == 5:
                    assert len(words)**15 * (1 << 35) <= len(physical)**15
                    leaves += 1
                    continue
                already_seen = [i for i, (mask, _) in enumerate(maps) if not (mask & ~seen)]
                repeat = rng.choice(already_seen)
                assert len({(word >> repeat) & 1 for word in words}) == 1
                deterministic_queries += 1
                fresh_sites = [i for i, (mask, _) in enumerate(maps) if mask & ~seen]
                site = rng.choice(fresh_sites)
                for bit in (0, 1):
                    child = [w for w in words if (w >> site) & 1 == bit]
                    if child:
                        pending.append((child, seen | maps[site][0]))
            assert leaves**15 >= 1 << 35
            positive_leaves += leaves
    return cells, bridge_subsets, positive_leaves, deterministic_queries


def half_bit_controls():
    """Count actual positive path atoms and integrate the two-level recovery polynomial."""
    counted = 0
    for length in range(1, 8):
        scopes = [tuple(range(2*i, 2*i+3)) for i in range(length)]
        checks = [sum(1 << j for j in scope) for scope in scopes]
        site_count = 2*length + 1
        for signing in (0, (1 << length)-1):
            hits = sum(all(((word & row).bit_count() % 2) == ((signing >> i) & 1)
                           for i, row in enumerate(checks)) for word in range(1 << site_count))
            assert hits == 1 << (length+1)
            counted += 1 << site_count

    # Recover via either root check. Each of its two other bits has acceptance p+p^2-p^3.
    local = {1: 1, 2: 1, 3: -1}
    def integral_power(power):
        return sum(Fraction(prod(local[j] for j in exponents), 1+sum(exponents))
                   for exponents in product(local, repeat=power))
    rank_fraction = 2*integral_power(2) - integral_power(4)
    assert rank_fraction == Fraction(3626, 6435) > Fraction(8, 15)
    return counted, rank_fraction


def alternative_corners(corner):
    return [(j, corner ^ (7 ^ (1 << j))) for j in range(3)
            if (corner ^ (7 ^ (1 << j))) not in (0, 7)]


def signed_corner(scope, corner):
    return tuple(-v if (corner >> j) & 1 else v for j, v in enumerate(scope))


def same_syndrome_controls():
    position_law = Counter()
    for corner in range(8):
        choices = alternative_corners(corner)
        for j, other in choices:
            assert (corner ^ other).bit_count() == 2 and other not in (0, 7)
            position_law[j, (corner >> j) & 1] += Fraction(1, 8*len(choices))
    assert set(position_law.values()) == {Fraction(1, 6)} and len(position_law) == 6

    triples = [signed_corner((1, 2, 3), f) for f in range(8)]
    enumerated = minima = gauges = 0
    for decorated, anchor in product((False, True), range(2)):
        printed = [print_native([row], decorated) for row in triples]
        root, last, _ = printed[0]
        masks = [literal_masks(blocks[0]) for _, _, blocks in printed]
        maps = [spin_maps([row], decorated, anchor) for row in triples]
        for word in range(8):
            words = [(i << root) | (anchor << (root-1)) | word for i in range(1 << (last-root))]
            tables = [[loss(rows, physical) for physical in words] for rows in masks]
            enumerated += len(words)*len(triples)
            for left, right in combinations(range(8), 2):
                difference = left ^ right
                if difference.bit_count() != 2:
                    continue
                j = (7 ^ difference).bit_length() - 1
                actual = min(a+b for a, b in zip(tables[left], tables[right]))
                assert actual == int(((word ^ left) >> j) & 1 == 0)
                private_gauge = 0
                for i, (a, b) in enumerate(zip(maps[left], maps[right])):
                    assert a[0] == b[0]
                    if a[1] != b[1]:
                        private_gauge |= 1 << i
                assert private_gauge & ((1 << root)-1) == 0
                lifted = [lift_word([triples[f]], word, decorated, anchor, True) for f in (left, right)]
                assert lifted[0] ^ lifted[1] == private_gauge
                minima += 1
                gauges += len(maps[left])

    scopes = petersen_blocks()
    rows = signed_blocks(scopes, [-1] + [1]*9)
    rng = Random(62991)
    common, matched = [], []
    for row in rows:
        corner = sum(int(lit < 0) << j for j, lit in enumerate(row))
        j, other = rng.choice(alternative_corners(corner))
        matched.append(signed_corner(tuple(map(abs, row)), other))
        common.append(j)
    masks = literal_masks(matched)
    assert loss(masks, 0) == loss(masks, (1 << 15)-1) == 0
    unaries = [row[j] for row, j in zip(rows, common)]
    counts = Counter(unaries)
    optimum = sum(min(counts[i], counts[-i]) for i in range(1, 16))
    scores = [sum(not literal_truth(x, lit) for lit in unaries) for x in range(1 << 15)]
    assert min(scores) == optimum
    for decorated in (False, True):
        native = []
        for group in (rows, matched):
            _, _, blocks = print_native(group, decorated)
            native += [literal_masks(row for block in blocks for row in block)]
        for x in [scores.index(optimum), *range(0, 1 << 15, 499)]:
            paths = []
            for lit, j in zip(unaries, common):
                selected = j if literal_truth(x, lit) else (j+1) % 3
                paths.append(tuple(int(i > selected) for i in range(4)))
            for anchor in range(2):
                word = assemble_paths(paths, 15, x, decorated, anchor)
                assert sum(loss(m, word) for m in native) == scores[x]
    return enumerated, minima, gauges, len(scores), optimum


def pricing_control():
    d = 8192
    gap = Fraction(29, 256) / (1 + Fraction(1, d))
    density = Fraction(2, d) / (1 - Fraction(1, 256))
    assert gap == Fraction(928, 8193) > Fraction(9, 80) > Fraction(3, 32)
    assert density == Fraction(1, 4080) and density+3-256*gap < -25
    chain_gap = Fraction(29, 256) / (1 + Fraction(8, d))
    chain_density = Fraction(16, d) / (1 - Fraction(1, 256))
    assert chain_gap == Fraction(116, 1025) and chain_density == Fraction(1, 510)
    assert chain_density + 3 - 256*chain_gap < -25
    assert Fraction(1, 8160) + 3 - 256*Fraction(15, 128) < -26
    assert 64*d*Fraction(1, 256*d) == Fraction(1, 4)  # beta^(1/8)
    t = Fraction(1, 1 << 256)
    results = []
    for decorated, lower in ((False, 18), (True, 36)):
        values = [clause_weight((1,)*k + (0,)*(3-k), t, decorated) for k in range(4)]
        product_ratio = values[1]**3 * values[3] / lower**4
        assert 4 < product_ratio < 8
        assert values[0] < 8*lower*t and all(lower <= v < 8*lower for v in values[1:])
        results.append(float(product_ratio))
    return gap, density, chain_gap, chain_density, results


if __name__ == '__main__':
    print('literal section scores, affine path triples tried, best paths:', *local_sections())
    print('source words, signed atoms, physical Gram indices / distinct pairings, localized rows, row scores:',
          *microscopic_control())
    print('cleanup fixtures, bridge subsets, loss budgets:', *cleanup_control())
    print('supported atoms, path subsets, adaptive leaves and redundant queries:', *supported_parities_and_reads())
    print('full source path words and outside-column rank fraction:', *half_bit_controls())
    print('same-syndrome native atoms, shared minima, private gauges, source costs and minimum:',
          *same_syndrome_controls())
    print('native gap, variable density, fourfold projected-score ratios:', *pricing_control())
