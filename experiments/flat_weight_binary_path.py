"""Three perfect binary matchings with a SAT bit determined by multiplicity."""

import argparse
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

from reading_one_affine_path_syndrome import corner_clause, loss, truth


BONUS = 2000


def logical_rows(source, bonus=BONUS):
    """Return signed 2-CNF rows, switch ID, original variable names and baseline size."""
    if not source or any(len(row) != 3 or any(type(v) is not int or not v for v in row) for row in source):
        raise ValueError("Expected a nonempty list of signed ternary clauses")
    if type(bonus) is not int or bonus < 0:
        raise ValueError("The number of bonus bits must be a nonnegative integer")
    names = sorted({abs(lit) for row in source for lit in row})
    labels = {v: i+1 for i, v in enumerate(names)}
    switch = len(names) + 1
    next_id = switch + 1
    rows = []
    for row in source:
        choice = list(range(next_id, next_id+3))
        next_id += 3
        for i, lit in enumerate(row):
            var = labels[abs(lit)]
            rows.extend([(switch, -choice[i]), (-choice[i], var if lit > 0 else -var),
                         (-choice[i], -choice[(i+1) % 3])])
            for _ in range(bonus):
                rows.append((-next_id, choice[i]))
                next_id += 1
    baseline = 469 * bonus * len(source) // 500
    for _ in range(baseline):
        rows.append((-next_id, -switch))
        next_id += 1
    return rows, switch, names, baseline


def binary_layers(rows, simple=False):
    """Physical site 2i is literal occurrence i. Its mate has the opposite value."""
    if not rows or any(len(row) != 2 or not all(row) or abs(row[0]) == abs(row[1]) for row in rows):
        raise ValueError("Each logical OR must name two distinct variables")
    positive_ports = defaultdict(list)
    literals = [lit for row in rows for lit in row]
    for i, lit in enumerate(literals):
        positive_ports[abs(lit)].append(2*i + int(lit < 0))
    middle = []
    for j in range(len(rows)):
        b = 4*j
        middle.extend([((b, b+2), 14), ((b+1, b+3), 15)])
    if simple:
        singletons = [v for v, ports in positive_ports.items() if len(ports) == 1]
        if len(singletons) == 1:
            raise ValueError("A simple padded layout needs zero or at least two singleton variables")
        start = len(literals)
        for i, v in enumerate(singletons):
            positive_ports[v].append(2*(start+i))
            nxt = (i+1) % len(singletons)
            middle.append(((2*(start+i), 2*(start+nxt)+1), 15))
            literals.append(v)
    first = [((2*i, 2*i+1), 6) for i in range(len(literals))]
    last = [((before ^ 1, after), 14) for ports in positive_ports.values()
            for before, after in zip(ports, ports[1:] + ports[:1])]
    return literals, (first, middle, last)


def instance(source, simple=False, bonus=BONUS):
    # In the padded version make the singleton inventory depend on size alone.
    if simple and min(Counter(abs(lit) for row in source for lit in row).values(), default=0) == 1:
        source = list(source)*2
    rows, switch, names, baseline = logical_rows(source, bonus)
    literals, layers = binary_layers(rows, simple)
    return source, rows, switch, names, baseline, literals, layers


def encode(literals, ones):
    word = bytearray(2*len(literals))
    for i, lit in enumerate(literals):
        word[2*i] = (abs(lit) in ones) ^ (lit < 0)
        word[2*i+1] = 1 - word[2*i]
    return word


def incoming_tables(path, logical_clause_count, last_matching):
    """Format the fixed prefix and the final OR matching for from_block_clauses."""
    end = 4 * logical_clause_count
    if end > len(path) or len(path) % 2 or not 0 < logical_clause_count:
        raise ValueError("Unexpected path size for the fixed prefix")
    quartets = ((1, 0, 0, 1), (0, 1, 1, 0), (1, 0, 1, 0))
    prefix = [(path[i:i+4], quartets) for i in range(0, end, 4)]
    prefix.extend((path[i:i+2], ((0, 1), (1, 0))) for i in range(end, len(path), 2))
    contacts = []
    for (i, j), mask in last_matching:
        if mask != 14:
            raise ValueError("Expected a positive OR at each last-round pair")
        contacts.append(((path[i], path[j]), ((0, 1), (1, 0), (1, 1))))
    return prefix, contacts


def accepts(layer, word):
    return all((mask >> (2*word[i]+word[j])) & 1 for (i, j), mask in layer)


def sector_counts(source, bonus):
    names = sorted({abs(v) for row in source for v in row})
    labels = {v: i+1 for i, v in enumerate(names)}
    dense = [[labels[abs(lit)] if lit > 0 else -labels[abs(lit)] for lit in row] for row in source]
    weight = 1 << bonus
    on = sum(prod(1+weight*sum(truth(lit, x) for lit in row) for row in dense)
             for x in range(1 << len(names)))
    return 1 << (len(names) + 469 * bonus * len(source) // 500), on


def check_wires():
    tested = feasible = saturated = 0
    cases = [[(1, -2)], [(1, 2), (-2, 3)], [(1, 2), (-1, 2), (-2, 3)]]
    for rows in cases:
        bits = max(abs(v) for row in rows for v in row)
        literals, layers = binary_layers(rows)
        expected = {bytes(encode(literals, {i+1 for i in range(bits) if x >> i & 1}))
                    for x in range(1 << bits) if not loss(rows, x)}
        actual = set()
        strict_middle = [(pair, 14) for pair, _ in layers[1]]
        for word in product(range(2), repeat=2*len(literals)):
            tested += 1
            if all(accepts(layer, word) for layer in layers):
                assert sum(word) == len(literals)
                actual.add(bytes(word))
                if accepts(strict_middle, word):
                    complement = tuple(1-bit for bit in word)
                    assert all(accepts(layer, complement) for layer in (layers[0], strict_middle, layers[2]))
                    assert all(word[i] != word[j] for layer in (layers[0], strict_middle, layers[2])
                               for (i, j), mask in layer)
                    saturated += 1
        assert actual == expected
        feasible += len(actual)
    return tested, feasible, saturated


def check_counts():
    tested = 0
    for source in [[(1, 1, -2)], [(1, 1, 2), (-1, 2, -2)], [(2, -1, 3)]]:
        for bonus in (0, 1):
            rows, switch, _, _ = logical_rows(source, bonus)
            counts = [0, 0]
            for x in range(1 << max(abs(v) for row in rows for v in row)):
                if not loss(rows, x):
                    counts[truth(switch, x)] += 1
                tested += 1
            assert tuple(counts) == sector_counts(source, bonus)
    return tested


def check_promises():
    yes = [corner_clause(i if i else 1, i) for i in range(8)]
    no = [corner_clause(i, i) for i in range(8)]
    records = []
    for simple in (False, True):
        for source in (yes, no):
            source, rows, switch, _, baseline, literals, layers = instance(source, simple)
            m, k = len(source), 2*len(literals)
            assert baseline == 1876*m and k == (47292 if simple else 31540)*m
            for layer in layers:
                used = bytearray(k)
                for (i, j), _ in layer:
                    assert i != j and not used[i] and not used[j]
                    used[i] = used[j] = 1
                assert all(used)
            if simple:
                edges = {tuple(sorted(pair)) for layer in layers for pair, _ in layer}
                assert len(edges) == 3*k//2
                # Every logical variable has a cycle; clause contacts connect
                # those cycles to the switch, including all added copies.
                adjacent = defaultdict(set)
                for a, b in rows:
                    adjacent[abs(a)].add(abs(b))
                    adjacent[abs(b)].add(abs(a))
                seen, stack = {switch}, [switch]
                while stack:
                    fresh = adjacent[stack.pop()] - seen
                    stack.extend(fresh)
                    seen.update(fresh)
                assert len(seen) == len(adjacent)
            for s in (0, 1):
                word = encode(literals, {switch} if s else set())
                assert word[0] == s and sum(word) == k//2 and all(accepts(a, word) for a in layers)
            c0, c1 = sector_counts(source, BONUS)
            optimum = min(loss(source, x) for x in range(8))
            high, low = (c0, c1) if optimum else (c1, c0)
            log_floor = (high//low).bit_length()-1
            assert Fraction(log_floor) > Fraction(k, 1200) + Fraction(k, 600 if simple else 400)
            assert 121*m > Fraction(k, 1200) + Fraction(k, 600 if simple else 400)
            assert 144*(Fraction(1, 2**96) + Fraction(2, 5*100*1024)) < Fraction(69, 100*1200)
            assert Fraction(1, 1200) + Fraction(1, 15) + Fraction(3, 10) - Fraction(3, 8) < -Fraction(1, 160)
            assert Fraction(1, 1200) + Fraction(1, 15) + Fraction(9, 128) - Fraction(1, 7) < -Fraction(1, 200)
            records.append((simple, optimum, k, log_floor))
            del layers, literals, rows
        # Compare fixed scopes and masks on smaller independently signed examples.
        p = instance(yes, simple, 2)[-1]
        q = instance(no, simple, 2)[-1]
        assert p[:2] == q[:2] and p[2] != q[2]
    return records


def microscopic_control():
    from check_affine_physical_xor_path import literal_syndrome_masses, scattered
    from check_physical_gate_graph import body_fixture
    from disjoint_xor_parity_blocks import from_block_clauses
    from scoring_two_binary_observation_layers import score

    body, rows, chunks = scattered(94110, 4)
    weights = literal_syndrome_masses(body, rows, chunks)
    printed, _, parent_ids = body_fixture(5, [(e, e+1) for e in range(4) for _ in range(24)],
                                          None, 1, 1, 5776)
    path = list(zip(parent_ids, parent_ids[1:]))
    _, wiring = binary_layers([(1, 2)])
    for tables in incoming_tables(path, 1, wiring[2]):
        sampler = from_block_clauses(printed, 2, 11, tables)
        assert all(len(edge) == 24 for block in sampler.stage.blocks for edge in block)
    reports = []
    for clause in ((1, 2), (-1, 2), (1, -2), (-1, -2)):
        _, layers = binary_layers([clause])
        # The third OR pairs saturate on the first opposite matching.
        words = [z for z in range(16)
                 if all(accepts(layer, [(z >> i) & 1 for i in range(4)]) for layer in layers)]
        m0, m1 = (sum(weights[w] for w in words if w & 1 == b) for b in range(2))
        assert len(words) == 3 and all(z.bit_count() == 2 for z in words)
        assert 0 < m0 < m1 and m1 != 2*m0
        for b in range(2):
            assert score(4, (layers[0], layers[1]), [(1, Fraction(1, 2))], {0: b}) == Fraction(1+b, 16)
        reports.append(float(Fraction(m1, m0+m1)))
    return len(printed), len(weights), reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", dest="emit", action="store_true", help="read signed ternary clauses as JSON")
    parser.add_argument("--simple", action="store_true", help="ensure all three matchings have distinct edges")
    args = parser.parse_args()
    if args.emit:
        source, rows, _, names, _, literals, layers = instance(json.load(sys.stdin), args.simple)
        json.dump({"old_variables": names, "old_clause_count": len(source), "first_edge": 0,
                   "logical_clause_count": len(rows), "edge_count": 2*len(literals), "layers": layers}, sys.stdout)
        print()
        return
    print("Full binary words, feasible encodings and saturated controls:", check_wires(), flush=True)
    print("Independent logical count checks over assignments:", check_counts(), flush=True)
    print("Simple, old optimum, physical parities, floor log2 correct reference odds:", check_promises())
    print("Named rows, literal microscopic masses and first-bit probabilities:", microscopic_control())


if __name__ == "__main__":
    main()
