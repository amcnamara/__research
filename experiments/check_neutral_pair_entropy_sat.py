"""Exhaustive logical sectors, raw scope partitions, physical weights and rejection under neutral pairs."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from affine_physical_xor_path import AffineParityPath
from check_affine_physical_xor_path import literal_syndrome_masses, scattered
from check_affine_xor_path_evidence import direct_loss
from check_physical_gate_graph import body_fixture
from disjoint_xor_parity_blocks import from_block_clauses
from neutral_pair_entropy_sat import accepts, compile_neutral_sat, opposed_rounds, signed_clause_bank
from xor_output_parity_path import ParityPath, ParityStage


def check_partition(rounds):
    read = [e for scope, _ in rounds.gate_tables for e in scope]
    assert len(read) == len(set(read)) and all(e in range(rounds.width) for e in read)
    assert all(1 <= len(scope) <= 3 for scope, _ in rounds.gate_tables)
    neighbors = [{e ^ 1} for e in range(rounds.width)]
    for scope, _ in rounds.gate_tables:
        for e in scope:
            neighbors[e].update(set(scope)-{e})
    assert max(map(len, neighbors)) <= 3
    seen, queue = {0}, [0]
    while queue:
        for u in neighbors[queue.pop()]-seen:
            seen.add(u)
            queue.append(u)
    return seen == set(range(rounds.width))


def literal_wire_supports():
    examples = [
        [((0,), 3)], [((0, 1), 7)], [((0, 1), 13), ((0,), 3)],
        [((0, 0, 1), 169), ((0, 1), 9), ((0,), 3)],
        [((0, 1), 13), ((0,), 3), ((0,), 3), ((0,), 3), ((0,), 3)],
    ]
    counted = intended = 0
    for gates in examples:
        r = opposed_rounds(gates)
        assert check_partition(r)
        logical = max(r.wire_signals)+1
        goal = {r.expand(z) for z in range(1 << logical) if accepts(gates, z)}
        actual = {z for z in range(1 << r.width) if r.matching_accepts(z) and accepts(r.gate_tables, z)}
        assert actual == goal and all(z.bit_count()*2 == r.width for z in actual)
        counted += 1 << r.width
        intended += len(actual)
    return len(examples), counted, intended


def sector_counts(instance):
    old = instance.variables
    clauses = [c for c, enabled in zip(instance.clauses, instance.enabled) if enabled]
    sat = sum(not direct_loss(clauses, dict(zip(old, assignment))) for assignment in product((0, 1), repeat=len(old)))
    return 1 << len(instance.baseline_bits), 1+(sat << len(instance.reward_bits))


def small_sectors():
    checked = logical = physical = 0
    inputs = [(((1, 2, 3),), (True,)), (((1, 1, 1), (-1, -1, -1)), (True, True)),
              (((1, 1, 1), (-1, -1, -1)), (True, False)),
              (((8, -8, 2), (-2, 8, -2)), (True, True)), ((), ())]
    for clauses, flags in inputs:
        obj = compile_neutral_sat(clauses, enabled=flags, pools=(1, 2))
        r = obj.rounds
        assert check_partition(r)
        truth = set()
        for switch, active in ((0, 0), (1, 0)):
            for bits in range(1 if switch else 2):
                truth.add(r.expand(obj.logical_word(switch, active, {}, baseline=bits)))
        for values in product((0, 1), repeat=len(obj.variables)):
            assignment = dict(zip(obj.variables, values))
            valid = not direct_loss([c for c, f in zip(clauses, flags) if f], assignment)
            for bonus in range(4):
                z = r.expand(obj.logical_word(1, 1, assignment, rewards=bonus))
                assert accepts(r.gate_tables, z) == valid
                if valid:
                    truth.add(z)
        all_valid = set()
        signals = 1+max(r.wire_signals)
        for w in range(1 << signals):
            if accepts(r.logical_tables, w):
                z = r.expand(w)
                assert r.matching_accepts(z) and accepts(r.gate_tables, z) and (z & 1) == w & 1
                all_valid.add(z)
        assert all_valid == truth and set(obj.witnesses()) <= truth
        assert tuple(sum((z & 1) == s for z in truth) for s in (0, 1)) == sector_counts(obj)
        checked += 1
        logical += 1 << signals
        physical += len(truth)
    return checked, logical, physical


def universal_controls():
    no = [tuple(v*b for v, b in zip((1, 2, 3), s)) for s in product((-1, 1), repeat=3)]
    yes = [(a*i, b*j, 4) for i, j in ((1, 2), (1, 3)) for a, b in product((-1, 1), repeat=2)]
    instances = [signed_clause_bank(4, f) for f in (no, yes)]
    raw = [obj.rounds for obj in instances]
    assert raw[0].wire_signals == raw[1].wire_signals
    assert [scope for scope, _ in raw[0].gate_tables] == [scope for scope, _ in raw[1].gate_tables]
    assert Counter((len(scope), mask) for scope, mask in raw[0].gate_tables) == Counter(
        (len(scope), mask) for scope, mask in raw[1].gate_tables)
    for obj, sat in zip(instances, (0, 8)):
        r = obj.rounds
        m, p = len(obj.clauses), len(obj.baseline_bits)
        assert check_partition(r) and p == 5*m+4 and len(obj.reward_bits) == 2*p
        source_occurrences = sum(len(scope) for scope, _ in r.logical_tables)
        assert source_occurrences == 15*m+2+6*p
        assert 2*source_occurrences <= r.width <= 4*source_occurrences <= 36*p
        used = {e for scope, _ in r.gate_tables for e in scope}
        bonuses = set(obj.baseline_bits+obj.reward_bits)
        unused_mates = [2*i+1 for i, v in enumerate(r.wire_signals) if v in bonuses]
        assert len(unused_mates) == 3*p and not used.intersection(unused_mates)
        assert sector_counts(obj) == (2**p, 1+sat*2**(2*p))
        for switch, z in enumerate(obj.witnesses()):
            assert r.matching_accepts(z) and accepts(r.gate_tables, z) and (z & 1) == switch
            assert z.bit_count()*2 == r.width
        # Integer powers independently check the envelope, decision and first-round rejection exponents.
        assert r.width+160*p < 200*p
        c0, c1 = sector_counts(obj)
        winner, loser = (c1, c0) if sat else (c0, c1)
        assert 2**(r.width+160*p)*loser**200 < winner**200
        assert (c0+c1)**200*2**(r.width+400*p) < 2**(100*r.width)
    return len(instances[0].clauses), len(instances[0].baseline_bits), raw[0].width


def exterior_rejection(rng):
    cases = 0
    for n in range(1, 7):
        for _ in range(10):
            floor = F(1, 11)
            grouped = F(0)
            total = 0
            for _ in range(4):
                needs = [rng.randrange(2) for _ in range(n)]
                means = [F(rng.randint(1, 10), 11) for _ in range(n)]
                local = sum(prod(p if b else 1-p for b, p in zip(z, means))
                            for z in product((0, 1), repeat=n) if tuple(needs) == z)
                mass = rng.randint(1, 50)
                grouped += mass*local
                total += mass
            assert grouped/total <= (1-floor)**n
            cases += 1
    return cases


def native_controls():
    r = opposed_rounds([((0, 1), 7)])
    k = r.width
    native, _, parents = body_fixture(k+1, [(j, j+1) for j in range(k) for _ in range(24)], None, 1, 1, 5104)
    names = list(zip(parents, parents[1:]))
    matching, gates = r.named_rounds(names)
    a, b = (from_block_clauses(native, 2, 11, layer) for layer in (matching, gates))
    assert all(len(gs) == 24 for st in (a.stage, b.stage) for block in st.blocks for gs in block)
    assert a.stage.patterns == (((0, 1), (1, 0)),)*2
    assert b.stage.patterns[0] == ((0, 0), (0, 1), (1, 0))
    local = ParityPath(a.body, ParityStage(a.body.stage, {}, 24))
    fixed = AffineParityPath(local, [])
    refs = 0
    for phase in (0, 1):
        one = fixed.stage_at(15, r.expand(0)).reference(phase)
        for old in range(4):
            assert fixed.stage_at(15, r.expand(old)).reference(phase) == one
            refs += 1
    body, rows, chunks = scattered(94110, 4)
    weights = literal_syndrome_masses(body, rows, chunks)
    full = [w for w in range(16) if r.matching_accepts(w) and accepts(r.gate_tables, w)]
    c0, c1 = (sum(weights[w] for w in full if (w & 1) == bit) for bit in (0, 1))
    assert (sum(w & 1 == 0 for w in full), sum(w & 1 == 1 for w in full)) == (2, 1)
    assert 0 < c1 < c0 and c0 != 2*c1
    for allowed in (r.matching_accepts, lambda w: accepts(r.gate_tables, w)):
        proposal = sum(v for w, v in enumerate(weights) if allowed(w))
        total = c0+c1
        assert sum(F(weights[w], total)**2 / F(weights[w], proposal) for w in full) == F(proposal, total)
    return len(native), refs, len(weights), len(full), float(F(c1, c0+c1))


if __name__ == "__main__":
    print("Tiny splitters, raw physical words, compatible words:", literal_wire_supports(), flush=True)
    print("Gated formulas, logical assignments, distinct valid physical syndromes:", small_sectors(), flush=True)
    print("Fixed-bank slots, baseline bits and physical parities on both signings:", universal_controls(), flush=True)
    print("Unused-mate rejection bounds with heterogeneous exteriors:", exterior_rejection(Random(77218)), flush=True)
    print("Printed rows, homogeneous atom checks, literal masses, joint words and first-bit probability:",
          native_controls(), flush=True)
