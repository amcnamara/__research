"""Independent gate lists, laps, graph matchings, and powers on succinct orbit inputs."""

from hashlib import sha256
from itertools import permutations, product
from random import Random

from check_first_negation_on_total_bipartite_matching import rank_by_augmentation
from succinct_reversible_orbits_in_a_fixed_matching_proof import (
    ClockPermutation, Gate, QuantifiedClock, quantified_board, same_orbit,
)


def truth_cnf(depth, truth):
    return tuple(tuple(-(i+1) if a >> i & 1 else i+1 for i in range(depth))
                 for a in range(1 << depth) if not truth >> a & 1)


def explicit_program(prefix, truth, level=0, assignment=0, target=0):
    if level == len(prefix):
        return [Gate(target) if truth >> assignment & 1 else None]
    left = 2*level+1
    right = left+1
    u = explicit_program(prefix, truth, level+1, assignment, left)
    v = explicit_program(prefix, truth, level+1, assignment | (1 << level), right)
    combine = [None, None, Gate(target, (left, right))]
    if prefix[level] == "E":
        combine[:2] = [Gate(target, (left,)), Gate(target, (right,))]
    return u+v+combine+v[::-1]+u[::-1]


def quantified_truth(prefix, truth):
    answers = [bool(truth >> i & 1) for i in range(1 << len(prefix))]
    for quantifier in reversed(prefix):
        half = len(answers)//2
        operation = any if quantifier == "E" else all
        answers = [operation(pair) for pair in zip(answers[:half], answers[half:])]
    return answers[0]


def check_qbf():
    count = gates = laps = inverses = 0
    rng = Random(44119)
    for depth in range(6):
        for qs in product("AE", repeat=depth):
            prefix = "".join(qs)
            truths = range(1 << (1 << depth)) if depth <= 2 else [
                0, (1 << (1 << depth))-1, rng.getrandbits(1 << depth)]
            for truth in truths:
                clauses = truth_cnf(depth, truth)
                source = QuantifiedClock(prefix, clauses)
                machine = quantified_board(prefix, clauses)
                expected = quantified_truth(prefix, truth)
                program = explicit_program(prefix, truth)+[None]
                assert len(program) == 1 << machine.clock_bits
                assert all(source.gate(j) == g for j, g in enumerate(program))
                gates += len(program)
                for bit in (0, 1):
                    current = bit
                    for lap in range(1, 4):
                        for _ in program:
                            current = machine.step(current)
                        assert current == bit ^ (expected and lap % 2)
                        laps += 1
                # The clock is a permutation even off the clean computation.
                names = range(machine.side) if depth <= 2 else [
                    rng.randrange(machine.side) for _ in range(12)]
                for x in names:
                    assert machine.step(x) != x
                    assert machine.step(machine.step(x), backwards=True) == x
                    inverses += 1
                count += 1
    return count, gates, laps, inverses


def check_rows():
    pairs = by_rank = 0
    counter = [0, 0]
    for n in range(2, 7):
        for order in permutations(range(n)):
            if any(i == a for i, a in enumerate(order)):
                continue
            for s in range(n):
                for t in range(n):
                    if t == s:
                        continue
                    rows = list((1 << i) | (1 << order[i]) for i in range(n))
                    rows[s] = rows[t]
                    graph = sum(row << (n*i) for i, row in enumerate(rows))
                    same = same_orbit(order.__getitem__, n, s, t)
                    rank = rank_by_augmentation(n, graph)
                    assert rank == n-1+same
                    counter[same] += 1
                    if not same:
                        orbit = {t}
                        x = order[t]
                        while x != t:
                            orbit.add(x)
                            x = order[x]
                        chosen_rows = orbit | {s}
                        neighbors = {j for i in chosen_rows for j in range(n) if rows[i] >> j & 1}
                        assert neighbors == orbit and len(neighbors)+1 == len(chosen_rows)
                    elif n <= 5:
                        assert any(all(rows[i] >> j & 1 for i, j in enumerate(p))
                                   for p in permutations(range(n)))
                        by_rank += 1
                    pairs += 1
    return pairs, tuple(counter), by_rank


def parity_and_powers():
    parity_cases = power_checks = 0
    for c in range(1, 5):
        period = 1 << c
        for table in range(1 << period) if c <= 3 else (0, 1, 15355, 65535):
            machine = ClockPermutation(c, 1, lambda j: Gate(0) if table >> j & 1 else None)
            assert same_orbit(machine.step, machine.side, 0, 1) == (table.bit_count() % 2)
            parity_cases += 1

        def p(j):
            return ((j & (j >> 1)).bit_count() & 1) ^ (j & 1)

        for b in (0, 1):
            def toggle(j):
                return p(j) ^ p((j+1) % period) ^ (b and j+1 == period)
            machine = ClockPermutation(c, 1, lambda j: Gate(0) if toggle(j) else None)
            for start in range(machine.side):
                j, z = divmod(start, 2)
                current = start
                for steps in range(3*period+2):
                    q, residue = divmod(j+steps, period)
                    assert current == 2*residue+(z ^ p(j) ^ p(residue) ^ (b & q))
                    current = machine.step(current)
                    power_checks += 1
    # A repeated control, a controlled target, and a nonexistent target decode to identity.
    for gate in (Gate(0, (1, 1)), Gate(0, (0,)), Gate(2)):
        machine = ClockPermutation(2, 2, lambda j: gate)
        assert all(machine.step(v) == (v+4) % 16 for v in range(16))
    return parity_cases, power_checks


def large_cells():
    depth = 96
    prefix = "AE"*(depth//2)
    machine = quantified_board(prefix, ((1, -2), (depth,), (-depth+1, depth)))
    random = Random(20261210)
    digest = sha256()
    for i in range(512):
        row = random.randrange(machine.side) if i else 0
        base = 1 if row == 0 else row
        nxt = machine.step(base)
        assert machine.missing(row, base) and machine.missing(row, nxt)
        assert not machine.missing(row, nxt ^ 1)
        assert machine.step(nxt, backwards=True) == base
        digest.update(nxt.to_bytes((2*machine.clock_bits+7)//8, "little"))
    return depth, machine.side.bit_length()-1, 1536, digest.hexdigest()


if __name__ == "__main__":
    print("Quantified inputs, addressed gates, repeated clean laps, inverse checks:", check_qbf())
    print("Distinct ordered orbit pairs, (deficient, matching), explicit permutation searches:", check_rows())
    print("One-work-bit parity selectors, closed-form power comparisons:", parity_and_powers())
    print("Growing depth, log2(side), local cell checks, successor digest:", large_cells())
