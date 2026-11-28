"""Check the addressed native circuit by evaluating its actual microscopic phase rows."""

from collections import Counter
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_ordinary_clause_covers_at_five_row_junctions import scramble
from local_quantum_circuits_on_signed_blocks import add, rotate
from local_seeds_on_ordinary_source_covers import signed_double_covers, sparse_scopes
from native_witness_circuit_on_ordinary_covers import NativeWitnessCircuit, copy_instructions
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover


def root_amplitudes(plan):
    values = dict.fromkeys(range(1, plan.last+1), 0)
    values.update(dict.fromkeys(plan.initial_pins(), 1))
    first, second = sorted(plan.roots)
    table = []
    for a, y, x in product(range(2), repeat=3):
        values.update({first: x, second: y, plan.anchor: a})
        energy = sum(direct_loss(plan.blocks[2*plan.root_clause+j], values) for j in (0, 1))
        table.append((-1)**energy)
    assert table == [(-1)**((x ^ y)*a) for a, y, x in product(range(2), repeat=3)]
    def after_echo(j, a):
        # Unnormalized exp(+i pi X_a/4), evaluated between the two literal phases.
        return (1, table[j+4*a]*table[j+4*(1-a)])
    assert all(after_echo(j, 0) == after_echo(j, 1) for j in range(4))
    # The symmetric rotation has c^2-s^2 = 2cs = 1/sqrt(2).
    # Opposite corners have equal amplitudes before these two rotations.
    output = [add(after_echo(j, 0), rotate(after_echo(j ^ 1, 0), -1)) for j in range(4)]
    assert output == [(0, 0), (2, -2), (2, -2), (0, 0)]
    return 8 * 2 * len(plan.blocks[0])


def apply_rows(plan, batch, bits):
    operations = copy_instructions(batch)
    if not operations:
        return 0, 0
    (h1, phase1, flip1, phase2, flip2, correction, h2, offsets) = operations
    assert h1 == h2 and phase1 == phase2 and flip1 == flip2
    targets = h1[1]
    corrections = correction[1]
    spectators = flip1[1]
    exponent = sum(bits[v] for v in corrections-targets) % 2
    slopes = {}
    for block, pos in phase1[1][1]:
        row = plan.blocks[block][pos]
        t, = targets.intersection(map(abs, row))
        p, = spectators.intersection(map(abs, row))
        signs = []
        for target in (0, 1):
            phase = 0
            for spectator_toggle in (0, 1):
                passed = False
                for lit in row:
                    v = abs(lit)
                    bit = target if v == t else bits[v] ^ (spectator_toggle and v == p)
                    passed |= bit == (lit > 0)
                phase ^= int(not passed)
            signs.append(phase)
        assert t not in slopes
        exponent ^= signs[0]
        slopes[t] = signs[0] ^ signs[1] ^ (t in corrections)
    assert all(slopes[g.target] == bits[g.control] for g in batch)
    # H diag(1,(-1)^s) H acts as X^s, including on a target initially one.
    for t, change in slopes.items():
        bits[t] ^= change ^ (t in offsets[1])
    return exponent, 4*len(batch)


def schedule(plan):
    phases = 0
    groups = 0
    for op, args in plan.instructions():
        if op == 'phase':
            phases += 1
            addresses = Counter((f//2, p) for f, p in args[1])
            assert all(count == 2 for count in addresses.values())
        else:
            sites = args[1] if op == 'exp_iX' else args
            members = Counter()
            for v in sites:
                if v < plan.anchor:
                    key = ('source', (v-1)//2)
                elif v > plan.anchor:
                    f, role = divmod(v-plan.anchor-1, plan.width)
                    key = ('private', f//2, role)
                else:
                    continue
                members[key] += 1
            assert all(count == 2 for count in members.values())
        groups += 1
    assert phases <= 20 * plan.height + 10
    return phases, groups


def circuit_fixture(base, source, walks, decorated, perfect):
    plan = NativeWitnessCircuit(base, source, walks, decorated)
    root_checks = root_amplitudes(plan)
    phases, groups = schedule(plan)
    words = []
    row_checks = native_rows = 0
    signs = []
    for orientation in (0, 1):
        bits = dict.fromkeys(range(1, plan.last+1), 0)
        for j, v in enumerate(sorted(plan.roots)):
            bits[v] = j ^ orientation
        phase = 0
        for batch in plan.copy_batches():
            sign, cost = apply_rows(plan, batch, bits)
            phase ^= sign
            row_checks += cost
        for v in plan.final_pins():
            bits[v] ^= 1
        source_loss = direct_loss(source, bits)
        full_loss = sum(direct_loss(block, bits) for block in plan.blocks)
        native_rows += sum(map(len, plan.blocks))
        if perfect:
            assert source_loss == full_loss == 0
            for clause in source:
                a, b = clause[:2]
                assert (bits[abs(a)] ^ (a < 0)) != (bits[abs(b)] ^ (b < 0))
        else:
            assert full_loss >= source_loss >= 3*len(source)//32
        words.append([bits[i] for i in range(1, plan.anchor)])
        signs.append(phase)
    assert signs[0] == signs[1]
    assert all(a != b for a, b in zip(*words))
    assert all(word[j] != word[j+1] for word in words for j in range(0, len(word), 2))
    return (plan.height, phases, groups, root_checks, row_checks, native_rows)


def main():
    rng = Random(10931)
    totals = [0]*4
    heights = []
    for n, degree, half in ((31, 3, 2), (63, 3, 3), (127, 4, 4), (255, 4, 5)):
        scopes = sparse_scopes(n, degree, half)
        signed = [tuple(v if rng.randrange(2) else -v for v in row) for row in scopes]
        base, yes, _, walks = signed_double_covers(signed)
        for rows in (yes, scramble(yes, 2, rng)):
            for decorated in (False, True):
                h, p, *counts = circuit_fixture(base, rows, walks, decorated, True)
                heights.append((n, h, p))
                totals = [a+b for a, b in zip(totals, counts)]
    print("tree heights and addressed phase depths", sorted(set(heights)), flush=True)
    print("sparse instruction groups, root rows, echo evaluations, final literal rows", *totals, flush=True)
    base, yes, no, walks = signed_double_covers(ordinary_cover(32, 1, False))
    dense = [0]*4
    for source, perfect in ((yes, True), (no, False)):
        rows = scramble(source, 2, rng)
        for decorated in (False, True):
            h, p, *counts = circuit_fixture(base, rows, walks, decorated, perfect)
            dense = [a+b for a, b in zip(dense, counts)]
    print("certified-gap instruction groups, root rows, echo evaluations, final literal rows", *dense, flush=True)


if __name__ == "__main__":
    main()
