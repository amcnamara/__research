"""Independent signed coefficient audit and exact fallback for missing matching profiles."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import partial
from hashlib import sha256
from itertools import combinations, product
from random import Random
from struct import pack
from unittest.mock import patch

import isolating_actual_lifts_of_matching_component_profiles as isolate
from affine_component_profiles_for_three_shore_sat_matchings import component_matching, lift_affine_tables
from check_affine_component_profiles_on_signed_sat_matchings import linked_cells
from check_sat_loss_at_five_row_junctions import print_native
from check_unconditioned_three_occurrence_native_sources import transformed
from rainbow_matchings_in_the_compact_sat_source import RainbowSource, printed_rows, projection
from three_shore_sat_matching_by_independent_color_parities import compact_matching_word, parity_basis


def profile(triples, selected, shore):
    value = 0
    for e in selected:
        value ^= 1 << triples[e][shore]
    return value


def compressed(selected, basis):
    return sum((sum(e in selected for e in group) % 2) << i for i, group in enumerate(basis))


def direct_matchings(triples, edges, a, b):
    rows = defaultdict(list)
    all_columns = {triples[e][b] for e in edges}
    for e in sorted(edges):
        rows[triples[e][a]].append(e)
    names = sorted(rows)
    for choice in product(*(rows[v] for v in names)):
        columns = tuple(triples[e][b] for e in choice)
        if len(set(columns)) == len(names) and set(columns) == all_columns:
            inversions = sum(x > y for i, x in enumerate(columns) for y in columns[i+1:])
            yield frozenset(choice), (-1)**inversions


def checked_sweep(triples, weights):
    edges = set(range(len(triples)))
    basis, _ = parity_basis(triples, edges, 0, 1)
    n = len({t[0] for t in triples})
    base = 1 << (2*n+1)
    scale = 1 << len(basis)
    exact = [[Counter() for _ in range(scale)] for _ in range(len(edges)+1)]
    allowed = defaultdict(set)
    minima = defaultdict(list)
    for selected, sign in direct_matchings(triples, edges, 0, 1):
        key = compressed(selected, basis)
        cost = sum(weights[e] for e in selected)
        allowed[profile(triples, selected, 2)].add(selected)
        minima[key].append((cost, selected))
        exact[0][key][cost] += sign
        for e in selected:
            exact[e+1][key][cost] += sign

    measured = []
    actual_transform = isolate.fwht

    def collect(values):
        transformed_values = actual_transform(values)
        measured.append(transformed_values)
        return transformed_values

    with patch.object(isolate, "fwht", collect):
        table = isolate.isolated_lifts(triples, edges, 0, 1, basis, weights)
    assert len(measured) == len(exact)
    nonzero_digits = negative_digits = 0
    for actual_row, expected_row in zip(measured, exact, strict=True):
        for actual, expected in zip(actual_row, expected_row, strict=True):
            assert actual % scale == 0
            encoded = actual // scale
            degree = 0
            parsed = {}
            while encoded:
                digit = (encoded + base//2) % base - base//2
                if digit:
                    parsed[degree] = digit
                    nonzero_digits += 1
                    negative_digits += digit < 0
                encoded = (encoded-digit) // base
                degree += 1
            assert parsed == {k: v for k, v in expected.items() if v}
    for key, selected in table.items():
        assert frozenset(selected) in allowed[key]
    for options in minima.values():
        minimum = min(cost for cost, _ in options)
        winners = [w for cost, w in options if cost == minimum]
        if len(winners) == 1:
            named = winners[0]
            assert table[profile(triples, named, 2)] == named
    return table, exact, len(exact)*scale, nonzero_digits, negative_digits


def find_missing(triples, edges, a, b, basis, target):
    """Search only the parity slice specified by target. Return a named lift or None."""
    extent = len({triples[e][a] for e in edges})
    options = []
    for j, group in enumerate(basis):
        parity = (target >> j) & 1
        options.append([choice for k in range(parity, len(group)+1, 2)
                        for choice in combinations(group, k)])
    other = edges.difference(*basis)
    trials = 0
    for parts in product(*options):
        trials += 1
        chosen = set().union(*parts)
        left = {triples[e][a] for e in chosen}
        right = {triples[e][b] for e in chosen}
        if len(chosen) != len(left) or len(chosen) != len(right):
            continue
        free = {e for e in other if triples[e][a] not in left and triples[e][b] not in right}
        rest, _ = projection(triples, free, a, b)
        if rest is not None and len(rest)+len(chosen) == extent:
            return chosen | rest, trials
    return None, trials


def missing_profile_acquisition(triples, edges, a, b, basis, *, rng):
    rank = len(basis)
    output = {}
    work = 0
    for _ in range(2*rank+2):
        weights = {e: rng.randint(1, 2*len(edges)) for e in sorted(edges)}
        output.update(isolate.isolated_lifts(triples, edges, a, b, basis, weights))
        work += 1
        if len(output) == 1 << rank:
            return output, work
    known = {compressed(word, basis) for word in output.values()}
    for label in range(1 << rank):
        if label in known:
            continue
        selected, trials = find_missing(triples, edges, a, b, basis, label)
        assert trials <= 1 << sum(len(group)-1 for group in basis)
        work += trials
        if selected is not None:
            assert compressed(selected, basis) == label
            output[profile(triples, selected, 3-a-b)] = selected
    return output, work


class Tied:
    @staticmethod
    def randint(low, high):
        return low


def coefficient_cases():
    colors = ((0,0,1), (2,2,0), (1,1,2))
    three = tuple((i,j,c) for i, row in enumerate(colors) for j,c in enumerate(row))
    counts = Counter()
    for ws in product((1,2), repeat=9):
        table, _, cells, digits, negative = checked_sweep(three, dict(enumerate(ws)))
        differences = [ws[3*i]-ws[3*i+1] for i in range(3)]
        separated = {1 << (2-i) for i in range(3)
                     if differences[(i+1)%3] != differences[(i+2)%3]}
        assert set(table) == separated
        counts.update(sweeps=1, cells=cells, digits=digits, negative=negative)
    # Four diagonal matchings each have sign +1; the single off-diagonal has sign -1.
    parallel = tuple((i,j,i) for i,j in ((0,0),(0,0),(0,1),(1,0),(1,1),(1,1)))
    for triples in (parallel, tuple((i,1-j,c) for i,j,c in parallel)):
        for ws in product((1,2), repeat=6):
            table, actual, cells, digits, negative = checked_sweep(triples, dict(enumerate(ws)))
            if len(set(ws)) == 1:
                assert abs(actual[0][0][sum(ws[:2])]) == 3 and not table
            counts.update(sweeps=1, cells=cells, digits=digits, negative=negative)
    for multiplicity in (2,3):
        n = 7
        tiled = tuple((i,i,i) for i in range(n) for _ in range(multiplicity))
        _, exact, cells, digits, negative = checked_sweep(tiled, dict.fromkeys(range(len(tiled)),1))
        assert exact[0][0][n] == multiplicity**n
        assert all(row[0][n] == multiplicity**(n-1) for row in exact[1:])
        counts.update(sweeps=1, cells=cells, digits=digits, negative=negative)
    # Under the implemented weights 1..18, each difference has a triangular law.
    weights = [Fraction(18-abs(x),18**2) for x in range(-17,18)]
    collision2 = sum(p**2 for p in weights)
    collision3 = sum(p**3 for p in weights)
    shared = 1-3*collision2+2*collision3
    assert shared == Fraction(93619,104976) and shared != (1-collision2)**3
    return three, parallel, counts, (collision2, collision3, shared)


def fallback_checks(three, parallel):
    rng = Random(69017)
    checked, rejected, slices = 0, 0, 0
    for triples in (three, parallel):
        edges = set(range(len(triples)))
        for a,b in combinations(range(3),2):
            _, allowed = projection(triples, edges, a, b)
            assert allowed == edges
            basis, _ = parity_basis(triples, edges, a, b)
            expected = defaultdict(set)
            for matching, _ in direct_matchings(triples, edges, a, b):
                expected[profile(triples, matching, 3-a-b)].add(matching)
            for source in (Tied(), rng):
                for algorithm in (isolate.acquire_by_isolation, missing_profile_acquisition):
                    table, _ = algorithm(triples, edges, a, b, basis, rng=source)
                    assert set(table) == set(expected)
                    assert all(frozenset(lift) in expected[key] for key, lift in table.items())
                    checked += len(table)
            for target in range(1 << len(basis)):
                word, trials = find_missing(triples, edges, a, b, basis, target)
                possible = [m for words in expected.values() for m in words if compressed(m,basis)==target]
                assert (word is None and not possible) or (word is not None and frozenset(word) in possible)
                assert trials <= 1 << sum(len(group)-1 for group in basis)
                slices += trials
                rejected += word is None
    # The extra component cannot repair the spurious fourth point of the first table.
    table, _ = missing_profile_acquisition(three, set(range(9)), 0, 1,
                                           parity_basis(three, set(range(9)),0,1)[0], rng=Tied())
    assert set(table) == {1,2,4}
    assert lift_affine_tables([table, {8:{9}}],4) == ("nonaffine",None)
    joined = three+((3,3,3),)
    actual = {profile(joined, m, 2) for m,_ in direct_matchings(joined,set(range(10)),0,1)}
    assert actual == {9,10,12} and 15 == 9 ^ 10 ^ 12
    basis = parity_basis(three, set(range(9)), 0, 1)[0]
    forced = {}
    for name, algorithm in (("original",isolate.acquire_by_isolation),
                            ("per missing point",missing_profile_acquisition)):
        for law, source in (("always tied",Tied()), ("uniform",Random(98123))):
            answer, work = algorithm(three, set(range(9)), 0, 1, basis, rng=source)
            forced[name,law] = work
            assert set(answer) == {1,2,4}
    assert forced["original","always tied"] == forced["original","uniform"] == 72
    assert forced["per missing point","uniform"] == 22
    return checked, rejected, slices, forced


def full_weight_join(tables, q):
    filtered = []
    for table in tables:
        triples = len(next(iter(table.values())))
        injective = {p: lift for p,lift in table.items() if p.bit_count() == triples}
        if not injective:
            return "infeasible", None
        filtered.append(injective)
    return lift_affine_tables(filtered, q)


def balanced_census():
    edges = set(range(9))
    counts = Counter()
    for red in combinations(range(9),3):
        for green in combinations(sorted(edges-set(red)),3):
            triples = [(e//3,e%3,0 if e in red else 1 if e in green else 2) for e in range(9)]
            table = {profile(triples,w,2): w for w,_ in direct_matchings(triples,edges,0,1)}
            before = component_matching(3, triples).status
            after, word = full_weight_join([table],3)
            assert (after == 'perfect') == (7 in table)
            assert word is None or (len(word)==3 and all(
                len({triples[e][i] for e in word})==3 for i in range(3)))
            counts[before,after] += 1
    assert counts == {("perfect","perfect"):1608, ("nonaffine","infeasible"):72}
    return counts


def literal_lift(rows, old, decorated):
    anchor, last, blocks = print_native(rows, decorated)
    word = bytearray(last+1)
    for i,v in old.items():
        word[i] = v
    cursor = anchor+1
    for row in rows:
        prior = 0
        for literal in row:
            value = prior or (word[abs(literal)] == (literal>0))
            word[cursor] = value
            word[cursor+1] = 1
            cursor += 3
            if decorated:
                word[cursor] = 1-prior
                cursor += 1
            prior = value
        cursor += 1
    assert cursor == last+1
    loss = sum(not any(word[abs(v)] == (v>0) for v in clause)
               for block in blocks for clause in block)
    return last, sum(map(len,blocks)), loss, sha256(word[1:]).hexdigest()[:16]


def numbered_word():
    q, triples = linked_cells(24)
    rows, _ = transformed(printed_rows(q,[(y,z,x) for x,y,z in triples]),Random(25403))
    model = RainbowSource(rows)
    old = model.source.robust_word().word
    words = [old]
    efforts = []
    for acquisition in (isolate.acquire_by_isolation, missing_profile_acquisition):
        receiver = partial(component_matching, acquire=partial(acquisition, rng=Random(39567)))
        decision, word = compact_matching_word(rows, solver=receiver)
        assert decision.rank == 2 and decision.status == 'perfect'
        for i in range(3):
            assert set(range(q)) == {model.triples[e][i] for e in decision.selection}
        words.append(word)
        efforts.append(decision.trials)
    results = []
    for decorated in (False,True):
        scored = [literal_lift(rows, bits, decorated) for bits in words]
        assert len({s[:2] for s in scored}) == 1 and [s[2] for s in scored] == [336,0,0]
        assert 16*scored[0][2] > len(rows)
        results.append(scored)
    digest = sha256(b"".join(pack("<iii",*row) for row in rows)).hexdigest()
    return q, len(rows), digest, efforts, results


if __name__ == '__main__':
    three, parallel, counts, common = coefficient_cases()
    print("Direct determinant and individual cofactor digits", dict(counts), flush=True)
    print("Two-way tie, three-way tie, simultaneous single-sweep success", common)
    print("Named lifts, absent profile slices, individual matching trials", fallback_checks(three,parallel))
    print("Full-weight filter on the balanced K3,3 census", dict(balanced_census()))
    print("Received shores, proper rows, work, numbered words before and after", numbered_word())
