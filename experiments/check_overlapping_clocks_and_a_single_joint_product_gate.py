"""Exact prefix, product-circuit and parsimonious bounded-arity layer controls."""

from bisect import bisect_left
from itertools import accumulate, combinations_with_replacement, product
from random import Random

from check_acquired_source_prefixes_on_two_complete_hall_files import disjoint_description
from prefix_parities_from_overlapping_terms_and_decomposable_circuits import (
    ArithmeticSelector, TermUnion, cube_prefix, fold, product_of_clause_and_equality_layers,
    word_from_circuit, word_from_terms,
)
from random_access_five_lane_hall_words import word_size


def cumulative(xs):
    return list(accumulate(xs, lambda x, y: x ^ int(y), initial=0))


def overlap_control():
    cubes = [(f, v) for f in range(8) for v in range(8) if not v & ~f]
    families = tests = refusals = 0
    for size in range(4):
        for terms in combinations_with_replacement(cubes, size):
            mult = [sum(i & f == v for f, v in terms) for i in range(8)]
            h = max(mult)
            reader = TermUnion(3, terms, overlap_cap=h)
            reference = cumulative(v > 0 for v in mult)
            assert [reader.prefix(k) for k in range(9)] == reference
            if h:
                try:
                    TermUnion(3, terms, overlap_cap=h-1)
                except ValueError:
                    refusals += 1
                else:
                    raise AssertionError("A real overlap was omitted")
            families += 1
            tests += len(reference)
    terms = ((5, 4), (3, 2), (5, 1))
    r = TermUnion(3, terms, overlap_cap=2)
    assert dict(r.consistent) == {1: 3, 2: 1}
    assert [k for k in range(9) if cube_prefix(3, terms, k) != r.prefix(k)] == [7, 8]
    assert all(disjoint_description(False).prefix(k) == r.prefix(k) for k in range(9))

    width = 96
    full = (1 << width)-1
    fixed = sorted((i << 80) | (i % 2) for i in range(128))
    even = [i for i in fixed if not i % 2]
    named = [(1, 1), *((full, k) for k in fixed)]
    large = TermUnion(width, named, overlap_cap=2)
    assert dict(large.consistent) == {1: 129, 2: 64}
    board, public = word_from_terms(width, named, overlap_cap=2)
    rng = Random(7397)
    stops = [0, 1 << width, *(rng.getrandbits(width) for _ in range(128)),
             *(k+delta for k in fixed for delta in (0, 1))]
    for stop in stops:
        assert large.prefix(stop) == ((stop//2+bisect_left(even, stop)) & 1)
    assert public.bit(2) == large.prefix(1 << width)
    print("Small DNF descriptions, prefix checks, detected overlap excesses; large intersections,",
          "stops and site-index width", families, tests, refusals, dict(large.consistent),
          len(stops), word_size(board.side).bit_length(), flush=True)


def equality_selector(d, puncture):
    c = ArithmeticSelector(2*d)
    pieces = []
    for j in range(d):
        x, y = c.variables[j], c.variables[d+j]
        pieces.append(c.join("xor", c.one, c.join("xor", x, y)))
    all_equal = fold(c, "and", pieces)
    if puncture:
        singleton = fold(c, "and", (c.join("xor", c.one, v) for v in c.variables))
        c.join("xor", all_equal, singleton)
    return c


def circuit_control():
    rng = Random(219)
    inputs = prefixes = probes = 0
    for width in range(1, 6):
        for _ in range(60):
            c = ArithmeticSelector(width)
            for _ in range(12):
                a, b = (rng.randrange(len(c.nodes)) for _ in (0, 1))
                op = rng.choice(("and", "xor"))
                c.join(op, a, b)
            target = cumulative(c.evaluate(i) for i in range(1 << width))
            check = [c.prefix(k, boundary_cap=width) for k in range(len(target))]
            assert target == check
            if not c.overlaps:
                assert check == [c.prefix(k) for k in range(len(target))]
            inputs += 1
            prefixes += len(check)
    for d in (1, 2, 3, 5, 40):
        length = 1 << (2*d)
        for puncture in (False, True):
            c = equality_selector(d, puncture)
            assert not c.overlaps
            board, word = word_from_circuit(c)
            stops = range(length+1) if d <= 3 else [0, length, *(rng.randrange(length) for _ in range(80))]
            for k in stops:
                q, r = divmod(k, 1 << d)
                parity = (q+int(q < r)) & 1
                assert c.prefix(k) == parity ^ bool(puncture and k)
                probes += 1
            assert word.bit(2) == int(puncture)
            if d == 40:
                print("Equality pairs, puncture flag, circuit gates, rank lower, original site width",
                      d, puncture, len(c.nodes), (1 << d)-int(puncture),
                      word_size(board.side).bit_length(), flush=True)
    print("General XOR/product DAGs, complete prefixes and equality selector probes",
          inputs, prefixes, probes, flush=True)


def satisfied(clauses, mask):
    return all(any(((mask >> (abs(v)-1)) & 1) ^ (v < 0) for v in row) for row in clauses)


def layer_control():
    tests = lifted = full = 0
    rng = Random(73819)
    cases = [(1, [(1,), (1,)]), (1, [(1,), (-1,)]), (2, [(1,)]), (1, [()]),
             (2, [(1, -1), (2,)]), (0, []), (2, [(1, 2), (1,), (-1,), (1,)])]
    for _ in range(60):
        width = rng.randrange(1, 4)
        clauses = []
        for _ in range(rng.randrange(1, 4)):
            sites = rng.sample(range(1, width+1), rng.randrange(1, width+1))
            clauses.append(tuple(v if rng.getrandbits(1) else -v for v in sites))
        cases.append((width, clauses))

    for j, (width, clauses) in enumerate(cases):
        c, split, incidence = product_of_clause_and_equality_layers(width, clauses)
        root = len(c.nodes)-1
        _, a, b = c.nodes[root]
        assert len(c.overlaps) == int(bool(c.width)) and (not c.overlaps or c.overlaps == [root])
        assert max(map(len, split), default=0) <= 3 and max(map(len, incidence), default=0) <= 3
        original = sum(satisfied(clauses, x) for x in range(1 << width))
        totals = 0
        for choice in range(1 << len(incidence)):
            encoded = sum(1 << site for i, group in enumerate(incidence)
                          if choice >> i & 1 for site in group)
            ok = c.evaluate(encoded)
            assert ok == satisfied(split, choice)
            totals += ok
            lifted += 1
        assert totals == original
        if c.width <= 9:
            direct = [c.evaluate(x) for x in range(1 << c.width)]
            assert sum(direct) == original
            full += len(direct)
            chosen = cumulative(direct)
            for k in (0, len(direct)//2, len(direct)):
                assert c.prefix(k, boundary_cap=c.width) == chosen[k]
        if j < 2:
            assert c.width == 6 and c.prefix(64, root=a) == 1 and c.prefix(64, root=b) == 0
            try:
                word_from_circuit(c)
            except ValueError:
                pass
            else:
                raise AssertionError("A shared product was accepted as decomposable")
            board, reader = word_from_circuit(c, boundary_cap=6)
            assert reader.bit(2) == (original & 1) and reader.bit(9) == 1-(original & 1)
            print("One product boundary, identical factor parities, direct count and original bits",
                  board.original.length, (1, 0), original, (reader.bit(2), reader.bit(9)), flush=True)
        tests += 1
    print("Parsimonious ternary source cases, equality-layer words, literal whole-table checks",
          tests, lifted, full, flush=True)


if __name__ == "__main__":
    overlap_control()
    circuit_control()
    layer_control()
