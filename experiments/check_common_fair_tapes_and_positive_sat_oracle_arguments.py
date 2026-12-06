"""Independently enumerate witness sets, flip original query bits, and evaluate paid gates."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from random import Random

import z3

from positive_parallel_sat_queries_for_a_paid_witness import ParallelSATWitness


@cache
def catalogue(n):
    return tuple(tuple(v if s else -v for v, s in zip(scope, signs))
                 for scope in combinations(range(1, n+1), 3) for signs in product((0, 1), repeat=3))


def feasible(raw):
    return sum(1 << w for w in range(8) if all(raw >> i & 1 or
               any((w >> (abs(l)-1) & 1) == (l > 0) for l in row)
               for i, row in enumerate(catalogue(3))))


def bucket(equations):
    return sum(1 << w for w in range(8)
               if all((w & a).bit_count() % 2 == b for a, b in equations))


def answer(group, kind):
    if kind == -1:
        return group.bit_count() >= 2
    if kind == 0:
        return bool(group)
    return any(group >> w & 1 and w >> (kind-1) & 1 for w in range(8))


def make_map(rng):
    while True:
        rows = [rng.randrange(8) for _ in range(3)]
        images = {tuple((a&w).bit_count() % 2 for a in rows) for w in range(8)}
        if len(images) == 8:
            return tuple((a, rng.randrange(2)) for a in rows)


@cache
def expressions(names):
    bits = [None, *(z3.Bool(f"v{i}") for i in range(1, names+1))]
    return tuple(z3.Or(*(bits[x] if x > 0 else z3.Not(bits[-x]) for x in row)) for row in catalogue(names))


def physical(q, sets, probes):
    base, full = q.permissions(0), q.permissions(255)
    copies = 1 + (q.kind == -1)
    rows = catalogue(q.names)
    assert len(base) == len(full) == len(rows)
    locations = {row: i for i, row in enumerate(rows)}
    fixed = [i for i, v in enumerate(full) if v == 0]
    changing = set()
    for k, row in enumerate(catalogue(3)):
        changed = q.permissions(1 << k)
        observed = [i for i, (a, b) in enumerate(zip(base, changed)) if a != b]
        expected = [locations[tuple((abs(x)+3*j) * (1 if x > 0 else -1) for x in row)] for j in range(copies)]
        assert observed == sorted(expected) and all((base[i], changed[i]) == (0, 1) for i in observed)
        changing.update(observed)
    assert changing.isdisjoint(fixed) and len(changing) == 8*copies
    solver = z3.Solver()
    clauses = expressions(q.names)
    solver.add(*(clauses[i] for i in fixed))
    for raw in probes:
        literal = q.permissions(raw)
        required = [i for i, v in enumerate(literal) if v == 0 and i not in fixed]
        # Hand the SMT checker literal clauses from the full byte vector.
        assert all(i in changing for i in required)
        solver.push()
        solver.add(*(clauses[i] for i in required))
        value = solver.check()
        assert value in (z3.sat, z3.unsat)
        solver.pop()
        assert (value == z3.sat) == answer(sets[raw] & bucket(q.equations), q.kind)
    return len(base), len(changing)


def independent_gate_stream(reader, sets):
    count = 256
    tapes = 1 << reader.tape_bits
    word = (1 << count)-1
    parity_universe = (1 << (tapes*count))-1
    repeated = parity_universe // word
    wires = []
    for q in reader.queries:
        region = bucket(q.equations)
        table = sum(int(answer(s & region, q.kind)) << i for i, s in enumerate(sets))
        wires.append(table * repeated)
    wires += [sum(word << (j*count) for j in range(tapes) if j >> i & 1) for i in range(reader.tape_bits)]
    inversions = 0
    for table, parents in reader.circuit.gates:
        if not parents:
            value = parity_universe if table else 0
        elif len(parents) == 1:
            assert table == 1
            value = parity_universe ^ wires[parents[0]]
            inversions += 1
        else:
            a, b = (wires[i] for i in parents)
            assert table in (8, 14)
            value = a & b if table == 8 else a | b
        wires.append(value)
    return [wires[o] for o in reader.outputs], inversions


def direct_run(pilots, tapes, raw_check):
    reader = ParallelSATWitness(3, pilots, tapes)
    sets = [feasible(i) for i in range(256)]
    assert set(sets) == set(range(256))
    probes = [sets.index(s) for s in (0, 1, 6, 255)]
    if raw_check:
        checks = [physical(q, sets, probes) for q in reader.queries]
        print("query bytes, eight-bit perturbation comparisons, changed coordinates, raw SAT decisions",
              sum(i for i, _ in checks), sum(8*i for i, _ in checks), sum(j for _, j in checks), 4*len(checks), flush=True)
    outputs, inversions = independent_gate_stream(reader, sets)
    successes = Counter()
    per_seed = Counter()
    types = Counter()
    records = {}
    joint = []
    for raw, possible in enumerate(sets):
        j = max([0, *(d for d in (1, 2, 3)
                      if 24*sum(bool(possible & bucket(h[:d])) for h in pilots) >= 7*len(pilots))])
        depth = min(3, j+1)
        for seed, hashes in enumerate(tapes):
            groups = [possible & bucket(h[:depth]) for h in hashes]
            first = next((g for g in groups if g.bit_count() == 1), 0)
            slot = 256*seed+raw
            flag, *bits = [v >> slot & 1 for v in outputs]
            named = sum(b << j for j, b in enumerate(bits))
            assert flag == int(bool(first)) and named == (first.bit_length()-1 if first else 0)
            if flag:
                assert possible >> named & 1
                assert all(raw >> k & 1 or any((named >> (abs(l)-1) & 1) == (l > 0) for l in row)
                           for k, row in enumerate(catalogue(3)))
                per_seed[seed] += 1
                successes[possible] += 1
            types["zero successes"] += bool(flag and named == 0)
            types["abstentions"] += int(not flag)
            types["abstentions with collision"] += int(not flag and any(g.bit_count() > 1 for g in groups))
            if possible in (0, 1, 6, 255):
                records[possible, seed] = (j, depth, tuple(groups), flag, named)
            joint.append((possible, seed, flag))
    worst = min(successes[s] for s in range(1, 256))
    print("queries, NOTs, independent tape count, worst, joint counts", len(reader.queries), inversions,
          len(tapes), worst, dict(types), "fixed-tape positive coverages", sorted(per_seed.values()), flush=True)
    return worst, records, joint


def exact_affine_laws():
    linear = [rows for rows in permutations(range(1, 8), 3)
              if len({tuple((w&a).bit_count()%2 for a in rows) for w in range(8)}) == 8]
    assert len(linear) == 168
    cells = [Counter() for _ in range(4)]
    for rows in linear:
        for shift in product((0, 1), repeat=3):
            h = tuple(zip(rows, shift))
            for d in range(4):
                cells[d][bucket(h[:d])] += 1
    moment_checks = 0
    for s in range(256):
        k = s.bit_count()
        for d, law in enumerate(cells):
            size = 8 >> d
            hist = Counter()
            for cell, multiplicity in law.items():
                hist[(s & cell).bit_count()] += multiplicity
            assert sum(hist.values()) == 1344
            mean = Fraction(k*size, 8)
            pairs = Fraction(k*(k-1)*size*(size-1), 8*7)
            assert sum(z*c for z, c in hist.items()) == 1344*mean
            assert sum(z*(z-1)*c for z, c in hist.items()) == 1344*pairs
            assert Fraction(hist[1], 1344) >= mean-pairs
            if d == 3:
                assert Fraction(hist[1], 1344) == Fraction(k, 8)
            moment_checks += 1
    print("invertible affine maps, witness-set/depth distributions", 1344, moment_checks, flush=True)


def geometry_and_reuse():
    # A plane is generated once by its three least points and their XOR.
    sets = ({0, 1, 2, 3}, {0, 1, 2, 4})
    hist = [Counter(), Counter()]
    for a, b, c in combinations(range(64), 3):
        fourth = a ^ b ^ c
        if fourth <= c:
            continue
        plane = {a, b, c, fourth}
        for counts, witnesses in zip(hist, sets):
            counts[len(plane & witnesses)] += 1
    probabilities = [Fraction(h[1], h.total()) for h in hist]
    assert hist[0].total() == hist[1].total() == 10416
    assert probabilities[0] != probabilities[1]
    assert all(sum(i*c for i, c in h.items()) == h.total()//4 for h in hist)
    print("six-name calibrated affine-plane singleton probabilities", probabilities, flush=True)

    # A single pilot reused as reader misses after its last occupied proper
    # prefix. Fresh readers still have positive success conditional on that J.
    for n in range(1, 10):
        successes = 0
        fresh = Fraction()
        for point in range(1 << n):
            j = next((i for i in range(n) if point >> i & 1), n)
            d = min(n, j+1)
            successes += int(point % (1 << d) == 0)
            fresh += Fraction(1, 1 << d)
        assert successes == 1
        assert fresh / (1 << n) >= Fraction(1, 3)
    print("one-pilot reuse versus independent reader, n=9", Fraction(successes, 1 << n), fresh / (1 << n))


def run():
    exact_affine_laws()
    geometry_and_reuse()
    pilots = [tuple((1 << i, v >> i & 1) for i in range(3)) for v in range(8)]
    rng = Random(7)
    tapes = [[make_map(rng) for _ in range(6)] for _ in range(16)]
    worst, records, joint = direct_run(pilots, tapes, True)
    assert worst == 11
    assert all(records[0, j][3:] == (0, 0) and records[255, j][0:2] == (3, 3) for j in range(16))
    zero = sum(records[1, j][3] for j in range(16))
    assert all(records[1, j][-1] == 0 for j in range(16))
    assert zero == 16 and all(records[1, j][:2] == (1, 2) for j in range(16))
    assert all(records[255, j][3] == 1 for j in range(16))
    assert all(sum(flag for s, k, flag in joint if k == j and s) < 255 for j in range(16))
    sparse = min(s for s in range(1, 256) if sum(flag for t, j, flag in joint if s == t) == 11)
    print("singleton-zero passes; worst witness mask, exact successful indices", zero, sparse,
          [j for s, j, flag in joint if s == sparse and flag], flush=True)

    mixed_pilots = [tuple((a, v >> i & 1) for i, a in enumerate((3, 4, 1))) for v in range(8)]
    collide = ((3, 1), (4, 0), (1, 0))
    isolate = ((1, 1), (2, 0), (4, 0))
    _, output, _ = direct_run(mixed_pilots, [[collide], [isolate]], False)
    assert output[6, 0] == (1, 2, (6,), 0, 0)
    assert output[6, 1] == (1, 2, (2,), 1, 1)
    assert bucket(collide[:2]) & 6 == 6 and 6 >> 3 & 1 == 0
    print("same input and two paid tapes, collision/isolated flags and words", output[6, 0], output[6, 1])


if __name__ == "__main__":
    run()
