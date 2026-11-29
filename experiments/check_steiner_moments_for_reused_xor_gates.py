"""Check ordinary clauses, shared affine gate equations and the degree-three Gram factor."""

from collections import Counter
from itertools import combinations, product
from random import Random

from steiner_moments_for_reused_xor_gates import SteinerMoments
from zero_loss_moments_on_the_printed_five_row_source import degree_four_table, petersen_blocks


def rhs(row):
    return (-1)**(1 + sum(v < 0 for v in row))


def check_atoms(functional, tested):
    counts = 0
    for wires in tested:
        weights = {spins: functional.atom_numerator(wires, spins)
                   for spins in product((-1, 1), repeat=len(wires))}
        assert min(weights.values()) >= 0 and sum(weights.values()) == 2**len(wires)
        for j in range(len(wires)):
            rest = wires[:j]+wires[j+1:]
            for spins in product((-1, 1), repeat=len(rest)):
                joined = sum(weights[spins[:j]+(t,)+spins[j:]] for t in (-1, 1))
                assert joined == 2*functional.atom_numerator(rest, spins)
        counts += len(weights)
    return counts


def shared_gates():
    rows = petersen_blocks()
    rng = Random(715)
    counts = Counter()
    for signs in ([1]*10, [-1]+[1]*9, [rng.choice((-1, 1)) for _ in rows]):
        reference, _ = degree_four_table(rows, signs)
        f = SteinerMoments(15, zip(rows, signs, strict=True))
        gates = []
        for a, b in combinations(range(1, 16), 2):
            phase = rng.choice((-1, 1))
            gates.append((a, b, phase, f.add_gate(a, b, phase)))
        for _ in range(100):
            a, b = rng.choices(range(len(f.labels)), k=2)
            phase = rng.choice((-1, 1))
            gates.append((a, b, phase, f.add_gate(a, b, phase)))
        for k in range(4):
            for sites in combinations(range(1, 16), k):
                mask = sum(1 << (i-1) for i in sites)
                assert f.moment(*sites) == reference.get(mask, 0)
                counts["old moments"] += 1
        for a, b, phase, z in gates:
            for w in range(len(f.labels)):
                assert f.moment(z, w) == phase*f.moment(a, b, w)
                counts["localized gates"] += 1
        for i, (a, u) in enumerate(f.labels):
            for j, (b, v) in enumerate(f.labels):
                assert f.moment(i, j) == a*b*(u == v)
                counts["Gram cells"] += 1
        tested = list(rows)+[(a, b, z) for a, b, _, z in gates]
        tested += [tuple(rng.choices(range(len(f.labels)), k=3)) for _ in range(400)]
        counts["atomic weights"] += check_atoms(f, tested)
    return counts


def binary_projective_source(dimension, seed):
    size = (1 << dimension)-1
    rng = Random(seed)
    rows = []
    for a, b in combinations(range(1, size+1), 2):
        c = a ^ b
        if c > b:
            rows.append(tuple(-v if rng.getrandbits(1) else v for v in (a, b, c)))
    return rows


def exact_sat(rows):
    """Branch on all completions, propagating unit clauses and recording distinct closed leaves."""
    clauses = [(sum(1 << (v-1) for v in row if v > 0),
                sum(1 << (-v-1) for v in row if v < 0)) for row in rows]
    stats = Counter()

    def visit(ones, zeros):
        stats["search nodes"] += 1
        while True:
            choices = Counter()
            missing = ~(ones | zeros)
            for positive, negative in clauses:
                if positive & ones or negative & zeros:
                    continue
                left = (positive | negative) & missing
                if not left:
                    stats["closed leaves"] += 1
                    return None
                if left & (left-1) == 0:
                    ones |= left & positive
                    zeros |= left & negative
                    stats["unit writes"] += 1
                    break
                while left:
                    bit = left & -left
                    choices[bit] += 1
                    left ^= bit
            else:
                if not choices:
                    return ones
                bit = max(choices, key=choices.get)
                left_answer = visit(ones | bit, zeros)
                if left_answer is not None:
                    return left_answer
                return visit(ones, zeros | bit)

    return visit(0, 0), stats


def genuine_negative():
    rows = binary_projective_source(6, 202)
    assert len(rows) == 651 and len({tuple(sorted((abs(a), abs(b))))
                                     for r in rows for a, b in combinations(r, 2)}) == 3*len(rows)
    answer, stats = exact_sat(rows)
    assert answer is None and stats["search nodes"] == 2*stats["closed leaves"]-1
    f = SteinerMoments(63, [(tuple(map(abs, r)), rhs(r)) for r in rows])
    for row in rows:
        spins = tuple(1 if v > 0 else -1 for v in row)
        assert f.atom_numerator(tuple(map(abs, row)), spins) == 0
    yes = []
    for row in rows:
        # Move to a mixed forbidden corner of the same parity. Both constant raw words then pass.
        scope = tuple(map(abs, row))
        yes.append(next(tuple(v*sgn for v, sgn in zip(scope, signs))
                        for signs in product((-1, 1), repeat=3)
                        if len(set(signs)) == 2 and rhs(signs) == rhs(row)))
    assert all(any(v > 0 for v in r) and any(v < 0 for v in r) for r in yes)
    assert exact_sat(yes)[0] is not None
    for row in yes:
        spins = tuple(1 if v > 0 else -1 for v in row)
        assert f.atom_numerator(tuple(map(abs, row)), spins) == 0
    return len(rows), stats


if __name__ == "__main__":
    print("Old Gram, named gate localizations and nonnegative local laws", shared_gates(), flush=True)
    print("True NO and equal-syndrome YES ordinary clauses, complete DPLL refutation",
          *genuine_negative(), flush=True)
