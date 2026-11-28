"""Check exact uniform-pulse isolation and full witnesses on renamed printed covers."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from random import Random

from check_affine_xor_path_evidence import direct_loss
from check_ordinary_clause_covers_at_five_row_junctions import scramble
from check_sat_loss_at_five_row_junctions import literal_masks, loss, print_native
from local_seeds_on_ordinary_source_covers import signed_double_covers, sparse_scopes
from ordinary_clause_covers_at_five_row_junctions import ordinary_cover
from uniform_cost_witness_on_ordinary_covers import UniformCostCircuit, pinned_polynomial, pulse_window, xor_labels


def mask(s):
    return sum(1 << (v-1) for v in s)


def character(s, word):
    return (-1)**((s & word).bit_count() % 2)


def polynomials():
    total = 0
    for dec, signs in product((False, True), product((1, -1), repeat=3)):
        row = tuple(v*s for v, s in enumerate(signs, 1))
        _, _, blocks = print_native([row], dec)
        rows = literal_masks(blocks[0])
        poly = pinned_polynomial([row], dec)
        active = sorted({v for j in poly for v in j})
        assert len(active) == 9
        co = {mask(k): value for k, value in poly.items()}
        for bits in range(1 << len(active)):
            word = mask(v for i, v in enumerate(active) if bits >> i & 1)
            assert sum(w*character(j, word) for j, w in co.items()) == 4*loss(rows, word)
            total += len(rows)
    return total


def root_energy(plan):
    pins, mult, rfield, afield = plan.initial_uniform_pins()
    x0, x1 = sorted(plan.roots)
    costs = []
    bits = dict.fromkeys(range(1, plan.last+1), 0)
    bits.update(dict.fromkeys(pins, 1))
    for a, b, c in product(range(2), repeat=3):
        bits[plan.anchor], bits[x0], bits[x1] = a, b, c
        energy = sum(direct_loss(block, bits) for block in plan.blocks)
        costs.append(energy - rfield*(b+c) - afield*a + mult*a*(b+c))
    assert len(set(costs)) == 1 and mult > 0
    return 8*sum(map(len, plan.blocks)), (mult, rfield)


def check_link_unitary(link, sequence):
    names = link.support()
    targets = {v: 1 << i for i, v in enumerate(names)}
    common = []
    for initial in range(1 << len(names)):
        amp = [0j] * (1 << len(names))
        amp[initial] = 1
        for op, args in sequence:
            if op == 'window':
                turn, supports = args
                inside = [s for s in supports if set(s) <= set(names)]
                assert len(inside) == 1
                bits = sum(targets[v] for v in inside[0])
                for x in range(len(amp)):
                    amp[x] *= 1 + int(4*turn)*1j*character(bits, x)
                continue
            turn, sites = args if op.startswith('exp_') else (0, args)
            for v in set(sites) & set(names):
                bit = targets[v]
                for x in range(len(amp)):
                    if x & bit:
                        continue
                    y = x ^ bit
                    a, b = amp[x], amp[y]
                    if op == 'H':
                        amp[x], amp[y] = a+b, a-b
                    elif op == 'X':
                        amp[x], amp[y] = b, a
                    elif op == 'exp_iZ':
                        amp[x], amp[y] = a*(1+int(4*turn)*1j), b*(1-int(4*turn)*1j)
                    else:
                        assert op == 'exp_iX'
                        amp[x], amp[y] = a+int(4*turn)*1j*b, b+int(4*turn)*1j*a
        flag = bool(initial & targets[link.control]) ^ link.offset
        out = initial ^ (targets[link.target] if flag else 0)
        assert amp[out] and all(a == 0 for j, a in enumerate(amp) if j != out)
        common.append(amp[out])
    assert len(set(common)) == 1
    return len(common)


def compiled(plan, perfect, full_windows, rng):
    root_rows, _ = root_energy(plan)
    raw = pinned_polynomial(plan.rows, plan.decorated)
    by_scope = defaultdict(list)
    for s, w in raw.items():
        projected = tuple(sorted(plan.base_name(v) for v in s))
        assert w == plan.terms[projected] * (1 if s else 2)
        if s:
            by_scope[projected].append(s)
    assert all(len(wires) == 2 for wires in by_scope.values())
    sites = {v for s in raw for v in s}
    literal_count = sum(map(len, plan.blocks))
    if full_windows:
        raw_word = mask(v for v in sorted(sites) if rng.randrange(2))
        literal = [r for block in plan.blocks for r in literal_masks(block)]
    base_words = []
    for orientation in (0, 1):
        bits = dict.fromkeys(range(1, plan.last+1), 0)
        bits[sorted(plan.roots)[orientation]] = 1
        base_words.append(bits)
    counts = Counter(root_rows=root_rows)
    seen = set()
    period_sum = 2
    sequence = iter(plan.steps())
    for batch in plan.batches():
        steps = [next(sequence) for _ in range(11 if batch[0].previous else 5)]
        if full_windows:
            for op, args in steps:
                if op != 'window':
                    continue
                turns, supports = args
                window = pulse_window(plan.terms, supports, turns)
                period_sum += window.period
                counts["windows"] += 1
                selected = set(supports)
                for j in raw:
                    projected = tuple(plan.base_name(v) for v in j)
                    kept = xor_labels(projected, window.labels) == 0
                    assert kept == (not j or tuple(sorted(projected)) in selected)
                if counts["windows"] <= 12 or counts["windows"] % 37 == 0:
                    center = raw_word ^ mask(plan.lift_sites(window.negative))
                    measured = 0
                    for g in range(window.period):
                        flip = [v for v in sites if (g & window.labels[plan.base_name(v)]).bit_count() % 2]
                        measured += loss(literal, center ^ mask(flip))
                    wanted = sum(character(mask(real), raw_word) for s in supports for real in by_scope[s])
                    assert 4*measured == window.period * (raw[()] + abs(plan.terms[supports[0]])*wanted)
                    assert window.angle * (F(measured) - F(window.period*raw[()], 4)) == turns*wanted
                    counts["literal_pulses"] += window.period*len(literal)
        for link in batch:
            shape = (bool(link.previous), link.port == link.control, link.offset)
            if shape not in seen:
                seen.add(shape)
                counts["unitary_columns"] += check_link_unitary(link, steps)
            for support in by_scope[link.support()]:
                actual = {plan.base_name(v): v for v in support}
                c, t = actual[link.control], actual[link.target]
                for bits in base_words:
                    bits[t] ^= bits[c] ^ link.offset
                counts["routed_edges"] += 1
    assert next(sequence, None) is None
    for bits in base_words:
        for v in plan.final_pins():
            bits[v] ^= 1
        old_loss = direct_loss(plan.rows, bits)
        native_loss = sum(direct_loss(block, bits) for block in plan.blocks)
        assert (old_loss == native_loss == 0) if perfect else (native_loss >= old_loss >= 3*len(plan.rows)//32)
        counts["final_rows"] += literal_count
    if full_windows:
        emitted = 0
        for op, args in plan.instructions():
            if op == 'all_phase':
                assert isinstance(args, F)
                emitted += 1
            else:
                sites_used = args[1] if op.startswith('exp_') or op == 'phase_on_one' else args
                mult = Counter(plan.base_name(v) for v in sites_used if v != plan.anchor)
                assert all(count == 2 for count in mult.values())
        assert emitted == period_sum
        counts["emitted_phases"] += emitted
    return counts


def main():
    rng = Random(77122)
    print("native rows in complete pinned Walsh expansions", polynomials(), flush=True)
    sparse = Counter()
    for sites, degree, half in ((15, 3, 2), (31, 3, 2), (63, 3, 3)):
        scopes = sparse_scopes(sites, degree, half)
        signed = [tuple(v if rng.randrange(2) else -v for v in row) for row in scopes]
        base, yes, _, walks = signed_double_covers(signed)
        for decorated in (False, True):
            plan = UniformCostCircuit(base, scramble(yes, 2, rng), walks, decorated)
            sparse.update(compiled(plan, True, True, rng))
    print("complete small uniform schedules", dict(sparse), flush=True)
    hostile = [(-1, 2, 3), (1, 3, 4), (-1, 4, 5), (1, 2, 5)]
    base, yes, _, walks = signed_double_covers(hostile)
    for decorated in (False, True):
        _, counts = root_energy(UniformCostCircuit(base, yes, walks, decorated))
        assert counts == (4, 2)
    print("opposed first-port signs with root multiplicity four", counts, flush=True)
    dense = Counter()
    base, yes, no, walks = signed_double_covers(ordinary_cover(32, 1, False))
    for source, perfect in ((yes, True), (no, False)):
        for dec in (False, True):
            plan = UniformCostCircuit(base, scramble(source, 2, rng), walks, dec)
            dense.update(compiled(plan, perfect, False, rng))
    print("certified-gap actual Pauli supports and final rows", dict(dense), flush=True)


if __name__ == "__main__":
    main()
