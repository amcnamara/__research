"""Compare signed packing with minors, explicit covers, literal words and random field scores."""

from collections import Counter
from itertools import combinations, product
from math import prod
from random import Random

from average_and_pointwise_projective_support import registered_prime
from balanced_incidence_projective_packing import (
    balanced_incidence, box_feasible, integral_cover, packing_core_word,
    padded_packing_word, predict_packing_bit, signed_incidence,
)
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_signed_degree_factor_prediction import affine_dimensions, packet
from counting_witnesses_from_prime_field_scores import padding_score
from pinned_gate_sign_cnf import zero_pad_rows
from signed_degree_factor_prediction import UnsupportedPackets, degree_core_word
from typical_projective_scores_of_three_cnf import bounded_occurrence_core, ternary_padded_formula


def covers(rows, n):
    return [w for w in product((0, 1), repeat=n)
            if all(sum(w[abs(v)-1] == int(v > 0) for v in row) == 1 for row in rows)]


def minors_balanced(rows, n):
    # Enumerate forbidden signed cycles only in the small independent check.
    matrix = [[int(j in row)-int(-j in row) for j in range(1, n+1)] for row in rows]
    for k in range(2, min(n, len(rows))+1):
        for indices in combinations(range(n), k):
            for selected in combinations(matrix, k):
                minor = [[r[j] for j in indices] for r in selected]
                if all(sum(map(abs, v)) == 2 for v in [*minor, *zip(*minor)]):
                    if sum(map(sum, minor)) % 4:
                        return False
    return True


def ring(r):
    rows = []
    for j in range(r):
        a, b, c = 3*j+1, 3*j+2, 3*j+3
        rows.extend([(3*((j-1) % r)+1, b, c), (a, b, c), (a, b, c)])
    return rows


def wall(h):
    vertices = 2*h*h
    edges = [(v, v+1) for v in range(vertices) if (v+1) % (2*h)]
    edges += [(v, v+2*h) for v in range(vertices-2*h) if (v//(2*h)+v % (2*h)) % 2 == 0]
    return [(a+1, b+1, vertices+j+1) for j, (a, b) in enumerate(edges)], vertices


def physical(rows, equality_count, compact=False):
    # Three ports per equality, and a singleton for each remaining slack variable.
    size = max(abs(v) for row in rows for v in row)
    uses = Counter()
    clauses = [r for i in range(equality_count)
               for r in packet((3*i+1, 3*i+2, 3*i+3), (0, 3))]
    fields = [j+1 for j in range(equality_count) for _ in range(3)]
    fields.extend(range(equality_count+1, size+1))
    incidences = []
    for row in rows:
        ports = []
        for v in row:
            j = abs(v)
            if j <= equality_count:
                assert uses[j] < 3
                old = 3*(j-1)+uses[j]+1
            else:
                old = 3*equality_count+j-equality_count
            uses[j] += 1
            if compact:
                fields.append(j)
                new = len(fields)
                incidences.append((old, new))
            else:
                new = old
            ports.append(new)
        mask = sum(int(lit < 0) << k for k, lit in enumerate(row))
        clauses.extend(packet(tuple(ports), (1,), mask))
    if compact:
        start = len(fields)+1
        pads = 3*((2*len(incidences)+2)//3)
        fields.extend([0]*pads)
        for j in range(start, start+pads, 3):
            clauses.extend(zero_pad_rows((j, j+1, j+2)))
        for k, (old, new) in enumerate(incidences):
            clauses.extend([(-old, new, start+2*k), (old, -new, start+2*k+1)])
    return clauses, fields


def shuffled_word(clauses, n, rng):
    names = range(1, n+1)
    signed, labels, _, _ = scramble(clauses, names, {v: (1, 1) for v in names}, rng)
    order = sorted(labels.values())
    out = packing_core_word(signed, order)
    assert out is None or (set(out) == set(order) and literal_test(signed, out))
    return out, signed, order


def check_controls(rng):
    r10 = [((j-1) % 5+1, -(j+1), (j+1) % 5+1) for j in range(5)]
    assert balanced_incidence(r10, 5) and not balanced_incidence([tuple(map(abs, r)) for r in r10], 5)
    passed = 0
    for mask in range(32):
        rows = [tuple((-1 if mask >> i & 1 else 1)*v for v in row) for i, row in enumerate(r10)]
        ref = covers(rows, 5)
        assert minors_balanced(rows, 5) and len(ref) <= 1
        clauses, fields = physical(rows, 5, compact=True)
        answer, _, _ = shuffled_word(clauses, len(fields), rng)
        assert (answer is not None) == bool(ref)
        passed += bool(ref)
    assert passed == 12
    # Two physical coordinates of an exact-one scope may belong to the same equality.
    for flip in range(8):
        clauses = packet((1, 2, 3), (0, 3))+packet((1, 2, 4), (1,), flip)
        ref = [w for w in product((0, 1), repeat=4) if literal_test(clauses, dict(enumerate(w, 1)))]
        answer, _, _ = shuffled_word(clauses, 4, rng)
        assert (answer is not None) == bool(ref)
    fano = [tuple((i+j) % 7+1 for j in (0, 1, 3)) for i in range(7)]
    assert all(len(set(a) & set(b)) == 1 for a, b in combinations(fano, 2))
    assert not balanced_incidence(fano, 7) and not minors_balanced(fano, 7) and not covers(fano, 7)
    assert box_feasible(fano, {})  # The uniform thirds survive every real test of the equations.
    clauses, fields = physical(fano, 7, compact=True)
    try:
        shuffled_word(clauses, len(fields), rng)
    except UnsupportedPackets:
        pass
    else:
        raise AssertionError("the Fano fractional cover escaped the recognition gate")

    small = []
    for trial in range(125):
        size = rng.randrange(3, 7)
        degree = Counter()
        rows = []
        for _ in range(rng.randrange(1, 7)):
            free = [j for j in range(1, size+1) if trial >= 95 or degree[j] < 3]
            if len(free) < 2:
                break
            row = rng.sample(free, rng.randrange(2, min(3, len(free))+1))
            degree.update(row)
            rows.append(tuple(v*rng.choice((-1, 1)) for v in row))
        tu = balanced_incidence(rows, size)
        assert tu == minors_balanced(rows, size)
        if tu:
            ref = covers(rows, size)
            word = integral_cover(rows, size)
            assert (word is not None) == bool(ref)
            if ref:
                assert tuple(word[j] for j in range(1, size+1)) in ref
            pins = {j: rng.randrange(2) for j in range(1, size+1) if rng.random() < 0.4}
            assert box_feasible(rows, pins) == any(all(w[j-1] == b for j, b in pins.items()) for w in ref)
        small.append(tu)
    return passed, len(small), sum(small)


def check_growth(rng):
    rings, walls = [], []
    for r in (1, 2, 4, 10):
        rows = ring(r)
        assert balanced_incidence(rows, 3*r)
        if r <= 4:
            assert len(covers(rows, 3*r)) == 2**r+1
        for empty in (False, True):
            test = list(rows)
            if empty:
                test[1] = tuple(-v for v in test[1])
            clauses, fields = physical(test, 3*r, compact=True)
            n = len(fields)
            assert n == 36*r and max(Counter(abs(v) for row in clauses for v in row).values()) == 8
            word, signed, order = shuffled_word(clauses, n, rng)
            assert (word is None) == empty
            instance = signed_incidence(signed, order)
            assert instance.size == 3*r and len(instance.rows) == 3*r
            if not empty:
                dim, directions, _ = affine_dimensions(signed, order)
                assert dim == directions == r+1
                if r >= 2:
                    try:
                        degree_core_word(signed, order)
                    except UnsupportedPackets:
                        pass
                    else:
                        raise AssertionError("the older degree-factor gate accepted the extensive mixture")
        rings.append((r, n, r+1))
    for h in (2, 3, 4):
        rows, vertices = wall(h)
        clauses, fields = physical(rows, vertices)
        compiled, n, _ = bounded_occurrence_core(clauses, len(fields))
        word, signed, order = shuffled_word(compiled, n, rng)
        assert word is not None
        dimension, directions, holes = affine_dimensions(signed, order)
        assert (dimension, directions, holes) == (vertices, vertices, len(rows))
        try:
            degree_core_word(signed, order)
        except UnsupportedPackets:
            pass
        else:
            raise AssertionError("the wall unexpectedly passed the former degree gate")
        walls.append((h, vertices, len(rows), n))
    fanouts = []
    for r in (4, 13):
        # Consecutive equality packets share names. Every private port p feeds its own exact-one.
        clauses = []
        for i in range(r):
            p, a, b = r+2+3*i, r+3+3*i, r+4+3*i
            clauses.extend(packet((i+1, i+2, p), (0, 3)))
            clauses.extend(packet((p, a, b), (1,)))
        compiled, n, _ = bounded_occurrence_core(clauses, 4*r+1)
        word, signed, order = shuffled_word(compiled, n, rng)
        instance = signed_incidence(signed, order)
        degrees = Counter(abs(v) for row in instance.rows for v in row)
        assert word is not None and sorted(degrees.values()) == [1]*(2*r)+[r]
        fanouts.append((r, n))
    return rings, walls, fanouts


def score_print(rng, r, trials, receive):
    logical = ring(r)
    core, fields = physical(logical, 3*r, compact=True)
    n = len(fields)
    join = 9*r+1  # A W port with seven core occurrences.
    total, p = (n+16)**3, registered_prime(n)
    names = range(1, total+1)
    if receive:
        rows = ternary_padded_formula(core, n, total, join)
        signed, labels, _, _ = scramble(rows, names, dict.fromkeys(names, (1, 1)), rng)
        word = padded_packing_word(signed, sorted(labels.values()))
        assert set(word) == set(labels.values()) and literal_test(signed, word)
        del signed, rows, labels, word
        opposite = list(logical)
        opposite[1] = tuple(-v for v in opposite[1])
        no_core, no_fields = physical(opposite, 3*r, compact=True)
        assert no_fields == fields and not covers(opposite, 3*r)
        no_rows = ternary_padded_formula(no_core, n, total, join)
        signed, labels, _, _ = scramble(no_rows, names, dict.fromkeys(names, (1, 1)), rng)
        assert padded_packing_word(signed, labels.values()) is None
        assert not predict_packing_bit(signed, labels.values())
    sols = [[bits[j-1] if j else 0 for j in fields] for bits in covers(logical, 3*r)]
    assert all(literal_test(core, dict(enumerate(w, 1))) for w in sols)
    hits = 0
    for _ in range(trials):
        # Uniform in the standard projective chart. Flipping and relabelling sites preserves support law.
        points = [(1, v) if v < p else (0, 1) for v in (rng.randrange(p+1) for _ in names)]
        scalar = sum(prod(points[j][b] for j, b in enumerate(w)) for w in sols)
        hits += bool(scalar*padding_score(p, points[n:]) % p)
    return (total, p, hits, trials)


if __name__ == "__main__":
    rng = Random(279108)
    print("R10 feasible signs, random matrices, TU matrices:", check_controls(rng), flush=True)
    print("Ring, wall and fanout certificates:", check_growth(rng), flush=True)
    print("Independent full-length projective scores:",
          score_print(rng, 1, 20, True), score_print(rng, 2, 10, False))
