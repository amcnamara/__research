"""Independently check recovered deletion sets, signed witnesses, long obstructions and support."""

from collections import Counter, defaultdict
from itertools import combinations
from random import Random

from average_and_pointwise_projective_support import registered_prime
from balanced_incidence_projective_packing import balanced_incidence, forbidden_cycle, signed_incidence
from check_balanced_incidence_projective_packing import minors_balanced, wall
from check_input_pivots_for_projective_witness_tensors import literal_test, scramble
from check_planar_faces_of_projective_exact_cover import accepts, reference_score
from check_signed_degree_factor_prediction import packet
from counting_witnesses_from_prime_field_scores import padding_score
from deleting_columns_from_signed_exact_cover import (
    block_obstructions, column_deletions, cover_after_deletions, deletion_core_word,
    deletion_padded_word, predict_deletion_bit,
)
from pinned_gate_sign_cnf import zero_pad_rows
from semantic_walsh_rank import solve_equations
from typical_projective_scores_of_three_cnf import ternary_padded_formula


def remove_cols(rows, cols):
    return [tuple(v for v in row if abs(v) not in cols) for row in rows]


def small_controls(rng):
    fano = [tuple((i+j) % 7+1 for j in (0, 1, 3)) for i in range(7)]
    witness = forbidden_cycle(fano, 7)
    assert len(witness[0]) == len(witness[1]) == 3
    assert column_deletions(fano, 7, 3, 7) is None
    assert len(column_deletions(fano, 7, 4, 7)) == 4
    assert cover_after_deletions(fano, 7, 4, 7) is None
    seen = Counter()
    for n in (3, 4, 5, 6):
        for _ in range(20):
            rows = [tuple(rng.choice((-1, 1))*v for v in rng.sample(range(1, n+1), rng.randint(1, 3)))
                    for _ in range(rng.randint(3, 8))]
            answer = next(cols for k in range(n+1) for cols in combinations(range(1, n+1), k)
                          if minors_balanced(remove_cols(rows, cols), n))
            size = len(answer)
            found = column_deletions(rows, n, size, n)
            assert found is not None and len(found) == size and minors_balanced(remove_cols(rows, found), n)
            if size:
                assert column_deletions(rows, n, size-1, n) is None
            wanted = {word for word in range(1 << n) if accepts(rows, word)}
            result = cover_after_deletions(rows, n, size, n)
            assert (result is not None) == bool(wanted)
            if result is not None:
                assert sum(result[v] << (v-1) for v in range(1, n+1)) in wanted
            seen[size, bool(wanted)] += 1
    return sorted(seen.items())


def bouquet(h, groups, petals, opposite=False, long=0):
    rows, owners = wall(h)
    last = max(max(row) for row in rows)
    hubs = tuple(range(1, groups+1))
    assert groups <= owners
    for j, hub in enumerate(hubs):
        for i in range(petals):
            if long and j % 2:
                # The two endpoints at the external wall vertex close one odd circuit.
                ring = [hub]+list(range(last+1, last+long))
                last += long-1
                for a, b in zip(ring, ring[1:]+ring[:1]):
                    last += 1
                    rows.append((a, b, last))
            else:
                x = -hub if opposite and j == 0 and i == 0 else hub
                y, z, w = last+1, last+2, last+3
                last += 3
                rows.extend(((x, y, w), (y, z, w), (z, x, w)))
    return rows, last, set(hubs)


def necklaces(r, layers):
    """Two long binary alternatives between a ternary row and a common column in each diamond."""
    rows, last = [], 5*r*layers
    for t in range(layers):
        offset = 5*r*t
        for i in range(r):
            b, x, y = offset+3*i+1, offset+3*i+2, offset+3*i+3
            previous = offset+3*((i-1) % r)+1
            rows.extend(((previous, x, y), (-x, b, offset+3*r+2*i+1), (y, b, offset+3*r+2*i+2)))
        if t:
            for j in (0, r//2):
                b = offset+3*j+1
                last += 1
                rows.append((b-5*r, b, last))
    return rows, last, {5*r*t+1 for t in range(layers)}


def theta(length):
    """Three internally disjoint paths of length 2*length+1 from one row to one column."""
    rows, endpoints = [], []
    last = 1
    for _ in range(3):
        path = list(range(last+1, last+length+1))+[1]
        last += length
        endpoints.append(path[0])
        for a, b in zip(path, path[1:]):
            last += 1
            rows.append((a, b, last))
    rows.append(tuple(endpoints))
    return rows, last


def growth():
    shapes, limits, thetas = [], [], []
    for h, groups, petals, long in ((2, 1, 3, 0), (3, 2, 3, 9), (4, 3, 3, 11), (6, 4, 3, 15)):
        for opposite in (False, True):
            rows, n, hubs = bouquet(h, groups, petals, opposite, long)
            assert not balanced_incidence(rows, n)
            hits = column_deletions(rows, n, groups, 3)
            assert hits == hubs and balanced_incidence(remove_cols(rows, hits), n)
            assert column_deletions(rows, n, groups-1, 3) is None
            # At each three-row petal, internal variables one half and its common slack zero work.
            # All original wall and odd-ring vertices also take one half with zero edge slacks.
            counts = Counter(abs(v) for row in rows for v in row)
            # Locate common slacks from the known construction for this independent half-point check.
            base, owners = wall(h)
            half = {v: int(v <= owners or counts[v] > 1) for v in range(1, n+1)}
            pos = len(base)
            for j in range(groups):
                for _ in range(petals):
                    if long and j % 2:
                        pos += long
                    else:
                        half[abs(rows[pos][2])] = 0
                        pos += 3
            assert all(sum(half[abs(v)] if v > 0 else 2-half[-v] for v in row) == 2 for row in rows)
            equations = [(sum(1 << (abs(v)-1) for v in row), (1+sum(v < 0 for v in row)) % 2)
                         for row in rows]
            assert solve_equations(equations, n) is not None
            word = cover_after_deletions(rows, n, groups, 3)
            assert (word is None) == opposite
        shapes.append((h, groups, n, long))
    for length in (2, 8, 25, 65):
        rows, n = theta(length)
        cycle = forbidden_cycle(rows, n)
        branch, _ = block_obstructions(rows, set())
        assert len(cycle[1]) == 2*length+1 and len(branch) == 3
        assert column_deletions(rows, n, 1, 3) is not None
        thetas.append((len(cycle[1]), len(branch)))
    for r in (4, 8, 16):
        rows, n, hits = necklaces(r, 1)
        branch, demand = block_obstructions(rows, set())
        assert len(branch) == len(forbidden_cycle(rows, n)[1]) == 2*r and not demand
        assert column_deletions(rows, n, 1, 3) is not None
        rows, n, hits = necklaces(r, 2)
        branch, demand = block_obstructions(rows, set())
        assert len(branch) >= r and not demand
        assert balanced_incidence(remove_cols(rows, hits), n)
        assert column_deletions(rows, n, 2, 3) is None
        limits.append((r, len(branch), len(hits)))
    return shapes, thetas, limits


def mixed_print(rows):
    # The shared ports of genuine equality packets remain visible after binary clone contraction.
    fields, clauses, uses = [], [], defaultdict(list)
    for row in rows:
        ports = []
        for v in row:
            fields.append(abs(v))
            ports.append(len(fields))
            uses[abs(v)].append(len(fields))
        mask = sum(int(v < 0) << i for i, v in enumerate(row))
        clauses.extend(packet(tuple(ports), (1,), mask))
    cycles = []
    for v, ports in uses.items():
        if len(ports) >= 3:
            equal = tuple(range(len(fields)+1, len(fields)+4))
            fields.extend([v]*3)
            clauses.extend(packet(equal, (0, 3)))
            cycles.extend([e, *ports[j::3]] for j, e in enumerate(equal))
        elif len(ports) == 2:
            cycles.append(ports)
    start = len(fields)+1
    guards = sum(map(len, cycles))
    fields.extend([0]*(3*((guards+2)//3)))
    for j in range(start, len(fields)+1, 3):
        clauses.extend(zero_pad_rows((j, j+1, j+2)))
    for cycle in cycles:
        for i, v in enumerate(cycle):
            clauses.append((-v, cycle[(i+1) % len(cycle)], start))
            start += 1
    assert max(Counter(abs(v) for row in clauses for v in row).values()) <= 8
    return clauses, fields


def physical_checks(rng):
    sizes = []
    for groups, side in ((1, 2), (2, 3)):
        for opposite in (False, True):
            rows, _, _ = bouquet(side, groups, 2, opposite, 7)
            core, fields = mixed_print(rows)
            names = range(1, len(fields)+1)
            signed, labels, _, _ = scramble(core, names, dict.fromkeys(names, (1, 1)), rng)
            recovered = signed_incidence(signed, sorted(labels.values()))
            assert len(recovered.rows) == len(rows)
            assert not balanced_incidence(recovered.rows, recovered.size)
            word = deletion_core_word(signed, sorted(labels.values()), groups, 3)
            assert (word is None) == opposite
            if word is not None:
                assert word.keys() == set(labels.values()) and literal_test(signed, word)
        sizes.append((groups, len(fields)))
    return sizes


def full_scores(rng):
    positive = [(1, 2, 4), (2, 3, 4), (3, 1, 4)]
    negative = [(1, 2, 4), (-2, 3, 4), (3, 1, -4)]
    outputs = []
    for rows in (positive, negative):
        core, fields = mixed_print(rows)
        words = {w for w in range(16) if accepts(rows, w)}
        assert len(words) == int(rows == positive)
        n = len(fields)
        total, p = (n+16)**3, registered_prime(n)
        names = range(1, total+1)
        printed = ternary_padded_formula(core, n, total, 1)
        assert max(Counter(abs(v) for row in printed for v in row).values()) == 8
        signed, labels, _, _ = scramble(printed, names, dict.fromkeys(names, (1, 1)), rng)
        order = sorted(labels.values())
        word = deletion_padded_word(signed, order, 1, 3)
        prediction = predict_deletion_bit(signed, order, 1, 3)
        assert prediction == bool(words) == (word is not None)
        if word is not None:
            assert set(word) == set(order) and literal_test(signed, word)
        agreements = 0
        for _ in range(12):
            points = [(1, x) if x < p else (0, 1) for x in (rng.randrange(p+1) for _ in names)]
            core_score = reference_score(fields, dict(enumerate(points[:n], 1)), words, p)
            actual = core_score*padding_score(p, points[n:]) % p
            agreements += prediction == bool(actual)
        outputs.append((total, p, prediction, agreements))
    return outputs


if __name__ == "__main__":
    rng = Random(127519)
    print("Small signed matrices and deletion minima", small_controls(rng), flush=True)
    print("Mixed walls, compressed theta paths and long mixed limits", growth(), flush=True)
    print("Scrambled physical core words", physical_checks(rng), flush=True)
    print("Independent full projective scores", full_scores(rng))
