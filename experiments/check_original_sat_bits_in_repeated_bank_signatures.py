"""Recover old signed clauses from repeated evaluation tables, including literal shared-domain marks."""

from collections import defaultdict
from itertools import combinations, product
from random import Random

from check_projection_consistency_on_hidden_repeated_questions import guarded_cycle, restriction
from check_qubit_thresholds_for_classical_sat_rounding import hidden_scores
from check_tensor_products_of_small_pauli_line_tests import packed
from identifying_left_queries_from_opposite_folded_banks import bank_scopes
from inferring_pauli_operators_from_signed_clause_parities import full_literal_parities, verify
from public_pauli_labels_on_folded_sat_stars import FoldedStarPrint
from recovering_original_clauses_from_repeated_query_evaluations import marked_relations, read_marked_scopes, recover_original
from rounding_named_pauli_clause_measurements import ordinary_loss, symplectic
from witness_consistency_on_repeated_folded_scopes import repeated_word


def local_tables():
    return [(q, f) for q in product(range(3), range(3, 6)) for f in range(2, 16, 2)]


def marked_records(inspect_cycles=None):
    rng = Random(611378)
    queries = local_tables()
    tables = [sum((f >> restriction(y, q) & 1) << y for y in range(64)) for q, f in queries]
    d = [sum(1 << y for y in range(64) if y & 7 != a and y >> 3 != b)
         for a, b in product((0, 3), (1, 2))]
    masks = {0}
    pairs = set()
    for domain in d:
        before = 0
        for y in range(64):
            if domain >> y & 1:
                after = before ^ (1 << y)
                both = [min(g, g ^ domain) for g in (before, after)]
                pairs.add(tuple(sorted(both)))
                atom = min(1 << y, (1 << y) ^ domain)
                pairs.add((0, atom))
                before = after
    for left, right in combinations(d, 2):
        common = left & right & ~(1 << (left.bit_length()-1)) & ~(1 << (right.bit_length()-1))
        pairs.add((0, common))
        for _ in range(24):
            a, b = (rng.getrandbits(64) & common for _ in range(2))
            if a != b:
                pairs.add((0, a ^ b))
    for pair in tuple(pairs):
        for mask in pair:
            # Join every extra mask to the common empty mask through real one-entry moves.
            while mask:
                following = mask & (mask-1)
                pairs.add((following, mask))
                mask = following
    for pair in pairs:
        masks.update(pair)
    order = sorted(masks)
    rng.shuffle(order)
    names = {g: (i+1, rng.randrange(2)) for i, g in enumerate(order)}
    sides = [rng.randrange(2) for _ in queries]
    arms = [[set(), set()] for _ in queries]
    parity_queries = [i for i, (_, f) in enumerate(queries) if f == 6]
    hostile = 0
    for a, b in pairs:
        usable = [D for D in d if not (a | b) & ~D and a < a ^ D and b < b ^ D]
        x, sx = names[a]
        y, sy = names[b]
        for h in (0, 1):
            edge = (*sorted((x, y)), h ^ sx ^ sy)
            for i, table in enumerate(tables):
                for side in (0, 1):
                    forced_mask = table if side else ~table
                    if any(not (D & forced_mask) & ~(a ^ b ^ (D if h else 0)) for D in usable):
                        arms[i][sides[i] ^ side].add(edge)
            if not h and len(usable) >= 2:
                assert all(edge not in arm for i in parity_queries for arm in arms[i])
                hostile += 1
    supplied = [tuple(frozenset(arm) for arm in pair) for pair in arms]
    banks, scopes = bank_scopes(supplied)
    assert len(scopes) == 1
    solved, marked = marked_relations(supplied)
    found = marked[0]
    origin = {tuple(sorted(arm)): (i, side) for i, pair in enumerate(arms) for side, arm in enumerate(pair)}
    order = [origin[bank[0]] for bank in banks]
    def label(y):
        return tuple((tables[i] >> y & 1) ^ sides[i] ^ side for i, side in order)
    assert found == {label(y) for y in range(64) if any(D >> y & 1 for D in d)}
    common = [y for y in range(64) if all(D >> y & 1 for D in d)]
    assert solved[0][1].keys() == {label(y) for y in common}
    for y in common:
        word = solved[0][1][label(y)]
        residual = {word[v] ^ flip ^ (g >> y & 1) for g, (v, flip) in names.items()}
        assert len(residual) == 1
    (_, (colors, paths, cycles)), = read_marked_scopes(supplied)
    if inspect_cycles is not None:
        encoded = {sum(b << i for i,b in enumerate(label(y))):y for y in range(64)}
        received_masks = {site:mask for mask,(site,_) in names.items()}
        inspect_cycles(supplied, tuple(scopes[0][1]), encoded, colors, cycles, received_masks)
    index = {c: j for j, c in enumerate(colors)}
    units = [1 << index[sum(b << i for i, b in enumerate(label(y)))] for y in range(64)]
    successes = total = 0
    for coeff in [*map(lambda j: 1 << j, range(64)), *(rng.getrandbits(64) for _ in range(512))]:
        visible = sum(u for y, u in enumerate(units) if coeff >> y & 1)
        feasible = all((visible & row).bit_count() % 2 == rhs for row, rhs in cycles)
        assert feasible == all((coeff & D).bit_count() % 2 for D in d)
        if feasible:
            computed = {v: offset ^ ((linear & visible).bit_count() % 2)
                        for v, (linear, offset) in paths.items()}
            assert len({computed[v] ^ flip ^ ((g & coeff).bit_count() % 2)
                        for g, (v, flip) in names.items()}) == 1
        successes += feasible
        total += 1
    return len(masks), len(pairs), hostile, len(found), len(common), len(common)*len(masks), total, successes


def latin():
    return [((i, 5+j, 10+(i+j) % 5), {((3, 5, 6, 7)[(i+2*j) % 4])})
            for i, j in product(range(5), repeat=2)]


def torus(side):
    rng = Random(99311+side)
    flips = rng.getrandbits(3*side*side)
    def site(bank, i, j):
        return bank*side*side+(i % side)*side+j % side
    rows = []
    for i, j in product(range(side), repeat=2):
        for s, t in ((0, 0), (1, 0), (0, 1), (1, 1), (2, 0)):
            variables = (site(0, i, j), site(1, i+s, j+t), site(2, i+2*s, j+2*t))
            rows.append((variables, {rng.choice((3, 5, 6, 7)) ^ restriction(flips, variables)}))
    pairs = [p for ids, _ in rows for p in combinations(ids, 2)]
    assert len(set(pairs)) == len(pairs)
    degree = defaultdict(int)
    for ids, holes in rows:
        assert restriction(flips, ids) not in holes
        for v in ids:
            degree[v] += 1
    assert set(degree.values()) == {5}
    return rows


def repeated_tables(rules, copies=2, dictator_gauge=None):
    # The generator's identities and gauges remain on the checker side.
    rng = Random(53267)
    n = 1+max(v for scope, _ in rules for v in scope)
    occurrences = defaultdict(list)
    serial = 0
    for scope, holes in rules:
        for _ in holes:
            for v in scope:
                occurrences[v].append(serial)
            serial += 1
    parents, gauges, dict_bits = {}, {}, {}
    relations, union, expected_by_scope = [], [], []
    full_f = (1 << (1 << copies))-1
    functions = []
    for f in range(2, full_f, 2):
        essential = {j for j in range(copies) if any((f >> y ^ f >> (y ^ (1 << j))) & 1
                                                    for y in range(1 << copies))}
        functions.append((f, essential))
    for selection in product(rules, repeat=copies):
        ids = {}
        for axes in product(range(3), repeat=copies):
            names = tuple(selection[j][0][a] for j, a in enumerate(axes))
            for f, essential in functions:
                key = f, tuple(('v', v) if j in essential else ('c', tuple(occurrences[v]))
                               for j, v in enumerate(names))
                if key not in parents:
                    parents[key] = len(parents)+1
                    gauges[parents[key]] = rng.randrange(2)
                    if len(essential) == 1 and dictator_gauge is not None:
                        gauges[parents[key]] = dictator_gauge
                q = parents[key]
                ids[q] = (axes, f)
                if len(essential) == 1:
                    j, = essential
                    dict_bits[q] = (j*n+names[j], gauges[q])
        columns = sorted(ids)
        rng.shuffle(columns)
        lookup = {}
        for bits in product(range(8), repeat=copies):
            if not all(len(set(holes))>1 or value not in holes for value, (_, holes) in zip(bits, selection)):
                continue
            choices = {axes: sum((bits[j] >> k & 1) << j for j, k in enumerate(axes))
                       for axes in product(range(3), repeat=copies)}
            label = tuple(gauges[q] ^ (f >> choices[axes] & 1) for q in columns for axes, f in (ids[q],))
            lookup[label] = bits
        words = {label: {} for label, bits in lookup.items()
                 if all(value not in holes for value, (_, holes) in zip(bits, selection))}
        relations.append((columns, words))
        union.append(set(lookup))
        expected_by_scope.append((selection, lookup))
    return n, relations, union, dict_bits, expected_by_scope


def ordinary_solution(clauses):
    holes = defaultdict(set)
    for row in clauses:
        ordered = sorted(row, key=abs)
        holes[tuple(map(abs, ordered))].add(sum((v < 0) << k for k, v in enumerate(ordered)))
    relations = []
    for sites, excluded in holes.items():
        valid = {}
        for y in set(range(8))-excluded:
            label = tuple(y >> k & 1 for k in range(3))
            valid[label] = dict(zip(sites, label))
        relations.append((sites, valid))
    return repeated_word(relations)[0]


def native_samples(rules, original, n, depth, factors, *, score=hidden_scores, draw_seed=None):
    # Masks are actual affine functions on one product of seven-label clause domains.
    # Their coefficients specify them exactly even when writing the truth table would be infeasible.
    rng = Random(333158+depth if draw_seed is None else draw_seed)
    printer = FoldedStarPrint(2*factors)
    sites, old = {}, {}
    options = {q: [a for a in range(1, 16) if q != a and not symplectic(a, q, 2)] for q in range(1, 16)}
    def parity(a):
        return a.bit_count() & 1
    for star in range(4):
        selection = [rules[(j+star) % len(rules)] for j in range(depth)]
        high = sum(max(set(range(8))-{min(holes)}) << (3*j) for j, (_, holes) in enumerate(selection))
        label = sum(original[(j % 2)*n+v] << (3*j+k)
                    for j, (scope, _) in enumerate(selection) for k, v in enumerate(scope))
        assert all((label >> (3*j) & 7) not in holes for j, (_, holes) in enumerate(selection))
        pivot = 1000000+star
        u_mask = sum(1 << (3*j+rng.randrange(3)) for j in range(depth))
        old[pivot] = parity(u_mask & label)
        def address(coefficient, constant):
            key = star, coefficient
            if key not in sites:
                sites[key] = len(sites)+1, rng.randrange(2)
            v, flip = sites[key]
            old[v] = flip ^ parity(coefficient & (label ^ high))
            return v, flip ^ constant ^ parity(coefficient & high)
        digits = [rng.randrange(1, 16) for _ in range(factors)]
        indices = rng.sample(range(67), 60)
        rows = []
        for k in range(30):
            side = k // 15
            coefficient = rng.getrandbits(3*depth)
            a, sa = address(coefficient, 0)
            b, sb = address(coefficient ^ u_mask, 1 ^ side)
            swap = rng.randrange(2)
            axis = packed([rng.choice(options[q]) for q in digits], 2)
            rows.append((side, (-1)**(swap ^ sa)*a, (-1)**(swap ^ sb)*b,
                         indices[2*k:2*k+2], axis, rng.randrange(2)))
        printer.star(pivot, packed(digits, 2), rng.randrange(2), rows)
    assert verify(printer.clauses, full_literal_parities(printer.clauses), 2*factors, printer.operators)
    result = printer.lift_word(old)
    assert ordinary_loss(printer.clauses, result) == 0
    return depth, factors, len(sites), score(printer.clauses, result, 62197+depth)


def recover_test(rules, physical=None):
    n, rows, union, actual, truth = repeated_tables(rules)
    result = recover_original(rows, union)
    decoded = {}
    for bank, lit in result.bank_literals.items():
        v, flip = actual[bank]
        meaning = v, flip ^ (lit < 0)
        assert decoded.setdefault(abs(lit), meaning) == meaning
    assert sorted(v for v, _ in decoded.values()) == list(range(2*n))
    measured = set()
    for row in result.clauses:
        lits = []
        for v in row:
            old, flip = decoded[abs(v)]
            lits.append((-1 if flip ^ (v < 0) else 1)*(old+1))
        measured.add(tuple(sorted(lits, key=abs)))
    expected = {tuple(sorted(((-1 if hole >> k & 1 else 1)*(1+i*n+v) for k, v in enumerate(ids)), key=abs))
                for i in range(2) for ids, holes in rules for hole in holes}
    assert measured == expected
    word = ordinary_solution(result.clauses)
    choices = result.scope_choices(word, rows)
    assert result.original_word(choices) == word
    original = {old: word[v] ^ flip for v, (old, flip) in decoded.items()}
    for label, (selection, table) in zip(choices, truth):
        assert table[label] == tuple(sum(original[i*n+v] << k for k, v in enumerate(scope))
                                     for i, (scope, _) in enumerate(selection))
    sizes = len(rows), sum(map(len, union)), len(actual), len(decoded), len(measured)
    return sizes, native_samples(rules, original, n, *physical) if physical else None


if __name__ == "__main__":
    print("Signed mask pairs, cross-domain exclusions, union and intersection", marked_records())
    print("Original variable and clause inverses on the guarded and linear sources",
          [recover_test(guarded_cycle(), (16, 896)), recover_test(latin(), (7, 280))])
    redundant = guarded_cycle()
    redundant[-1] = redundant[-1][0], [3, 3, 3, 3]
    print("Repeated identical original rows", recover_test(redundant))
    print("Linear five-occurrence grids and the complete two-round inversion on side three",
          [len(torus(s)) for s in (3, 5, 17, 31)], recover_test(torus(3)))
