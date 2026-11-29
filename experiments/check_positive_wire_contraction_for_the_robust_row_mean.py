"""Literal syndrome translations, positive gate and old-clause sums, and full-row certificates."""

from collections import Counter
from fractions import Fraction as F
from itertools import chain, product
from functools import reduce
from operator import xor
from random import Random

from affine_product_side_search import solve_rows
from boolean_gates_in_four_lift_matchings import EVEN
from check_random_row_on_the_robust_parity_reprint import old_formula
from check_sat_loss_at_five_row_junctions import print_native
from check_signed_dual_samples_for_the_robust_parity_reprint import projected_crossings
from native_reprint_of_robust_matching_losses import excess, native_parity_weights, raw_parity_rows, reprinted_clauses
from positive_wire_contraction_for_the_robust_row_mean import (
    clause_flags, contract, estimate_numbered, gate_factors, recover_source,
    registered_parities, registered_source_rows, row_estimate,
)
from robust_matching_repairs_on_four_row_lifts import RAW_TABLES, RobustMatchingLift, twin_pairs


def gate_tables():
    incident = [(i, 2+j, 4+(i^j)) for i, j in product(range(2), repeat=2)]
    highs = [tuple((word & sum(1 << v for v in row)).bit_count() % 2 for row in incident)
             for word in range(64)]
    found = Counter()
    for frame in product((1, 2, 4, 8, 7, 11, 13, 14), repeat=4):
        losses = Counter(sum((b ^ (15*h)).bit_count() for b, h in zip(frame, orientation))
                         for orientation in highs)
        found[tuple(sorted(losses.items()))] += 1
    assert found == {((4, 8), (8, 48), (12, 8)): 2048, ((6, 32), (10, 32)): 2048}
    return sum(found.values())*len(highs)


def logical_controls():
    checks = pressure = 0
    for signs in product((-1, 1), repeat=3):
        clause = tuple((i+1)*s for i, s in enumerate(signs))
        lift = RobustMatchingLift([clause], 13)
        private = [z for _, _, z, _ in lift.gates if z]
        for bits in product((0, 1), repeat=3):
            old = dict(zip((1, 2, 3), bits))
            expected = Counter()
            for auxiliary in product((0, 1), repeat=len(private)):
                word = {0: 0, **old, **dict(zip(private, auxiliary))}
                u = sum(word[z] != (c ^ (word[x] & word[y])) for x, y, z, c in lift.gates)
                expected[u] += 1
            counts = clause_flags(clause, old)
            assert dict(expected) == {i: n for i, n in enumerate(counts) if n}
            v = int(not any(old[abs(s)] ^ (s < 0) for s in clause))
            assert min(expected) == v and 1 <= counts[v] <= 5**v
            q = F(1, 64)
            norm = sum(n*q**i for i, n in enumerate(counts))
            assert norm <= q**v * 5**v * (1+32*q)
            assert sum((i-v)*n*q**i for i, n in enumerate(counts)) <= 32*len(lift.gates)*q*norm
            checks += 1
        for rho in (F(1, 4), F(1, 128)):
            good, bad = gate_factors(rho)
            q = bad/good
            tally = 0
            wires = sorted(set(lift.labels) - {0})
            for values in product((0, 1), repeat=len(wires)):
                word = {0: 0, **dict(zip(wires, values))}
                tally += q**sum(word[z] != (c ^ (word[x] & word[y])) for x, y, z, c in lift.gates)
            assert tally == contract([clause], (3, 1, 2), q)[0]
            pressure += 1
    return checks, pressure


def local_parity(frame, lift, g, values):
    defect = 0
    for j in range(lift.first_group[g], lift.first_group[g]+4):
        modules = lift.crossings[j][1]
        deltas = sum(values[lift.labels[m]] << i for i, m in enumerate(modules))
        tilt = sum(((t & deltas).bit_count() % 2) << t for t in EVEN)
        count = (frame[j] ^ tilt).bit_count()
        assert count in (1, 3)
        defect ^= int(count == 3)
    return defect


def syndrome_sample(lift, raw):
    pairs = twin_pairs(raw, lift.fibers)
    frame, weight = {}, 0
    for j, ((a, b, c), rhs) in enumerate(lift.base):
        value = RAW_TABLES[pairs[a] | pairs[b]<<2 | pairs[c]<<4] ^ rhs
        if j in lift.crossings:
            frame[j] = value
        else:
            weight += value.bit_count()
    offsets = lift.round_wires(raw)
    total_loss = weight + sum(pattern.bit_count() for pattern in frame.values())
    assert 2*(total_loss - 4*len(lift.gates) - 2*lift.old_loss(offsets)) >= weight
    changed = []
    for g, (x, y, z, flag) in enumerate(lift.gates):
        ids = sorted({x, y, z}-{0})
        mismatch = False
        for bits in product((0, 1), repeat=len(ids)):
            word = {0: 0, **dict(zip(ids, bits))}
            shifted = {w: v ^ offsets[w] for w, v in word.items()}
            mismatch |= local_parity(frame, lift, g, shifted) != (word[z] ^ flag ^ (word[x] & word[y]))
        changed.append(mismatch)
    assert 4*sum(changed) <= weight
    rho = F(1, 8)
    good, bad = gate_factors(rho)
    q = bad/good
    totals = [0, 0]
    ids = sorted(set(lift.labels)-{0})
    for bits in product((0, 1), repeat=len(ids)):
        word = {0: 0, **dict(zip(ids, bits))}
        totals[0] += q**sum(word[z] ^ flag ^ (word[x] & word[y]) for x, y, z, flag in lift.gates)
        totals[1] += q**sum(local_parity(frame, lift, g, word) for g in range(len(lift.gates)))
    assert rho**(2*sum(changed)) <= totals[1]/totals[0] <= 1/rho**(2*sum(changed))
    return bool(weight), bool(any(changed))


def actual_syndromes():
    rng = Random(2411)
    total = Counter()
    for clause in ((-1, -2, -3), (1, -2, -3)):
        lift = RobustMatchingLift([clause], 13)
        words = {0, rng.getrandbits(2*lift.fibers)}
        for x in range(8):
            words.add(lift.encode({i+1: x >> i & 1 for i in range(3)}))
        for module in range(len(lift.labels)):
            for f in lift.modules[module][(module % 6)//2][:2]:
                words.update((1 << (2*f), 2 << (2*f), 3 << (2*f)))
        # Flip either whole hubs or parts of them, including adjacent and sparse hubs.
        hubs = tuple(lift.hubs[0])
        for chosen in ((hubs[0],), hubs[:3], hubs[::2], hubs):
            for frame in (1, 2, 3):
                shared = {f for j in chosen for shore in lift.modules[j] for f in shore}
                words.add(sum(frame << (2*f) for f in shared))
        total.update(syndrome_sample(lift, word) for word in words)
    assert all(total[key] for key in ((False, False), (True, False), (True, True)))
    return dict(total)


def literal_coset_partitions():
    # Obtain the clean kernel's crossing image by eliminating the actual raw scope rows.
    lift = RobustMatchingLift([(-1, -2, -3)], 13)
    dual, clean_rank, _ = projected_crossings(lift)
    _, directions = solve_rows(((v, 0) for v in dual), 3*len(lift.crossings))
    directions = [v for v in directions if v]
    dim_clean = 2*lift.fibers-clean_rank
    multiplicity = 1 << (dim_clean-len(directions))
    image = [reduce(xor, (v for v, bit in zip(directions, flags) if bit), 0)
             for flags in product((0, 1), repeat=len(directions))]
    sites = (lift.modules[0][0][0], lift.modules[5][2][1])
    representatives = [0, 1 << (2*sites[0]), (1 << (2*sites[0])) | (2 << (2*sites[1]))]
    activities = [F(1, 8)]
    for decorated in (False, True):
        good, bad = native_parity_weights(decorated)
        activities.append(bad/good)
    total = 0
    gates = len(lift.gates)
    ids = sorted(set(lift.labels)-{0})
    for raw in representatives:
        pairs = twin_pairs(raw, lift.fibers)
        frame, clean_loss = {}, 0
        for j, ((a, b, c), rhs) in enumerate(lift.base):
            truth = RAW_TABLES[pairs[a] | pairs[b]<<2 | pairs[c]<<4] ^ rhs
            if j in lift.crossings:
                frame[j] = truth
            else:
                clean_loss += truth.bit_count()
        literal = Counter()
        for vector in image:
            h = clean_loss
            for i, observed in enumerate(frame.values()):
                lo = vector >> (3*i) & 7
                truth = lo | ((lo.bit_count() % 2) << 3)
                address_bits = sum((truth >> j & 1) << t for j, t in enumerate(EVEN))
                h += (address_bits ^ observed).bit_count()
            literal[h] += multiplicity
        wrong = Counter()
        for bits in product((0, 1), repeat=len(ids)):
            vals = {0: 0, **dict(zip(ids, bits))}
            wrong[sum(local_parity(frame, lift, g, vals) for g in range(gates))] += 1
        assert sum(literal.values()) == 1 << dim_clean
        for rho in activities:
            a, b = gate_factors(rho)
            literal_mass = sum(n*rho**h for h, n in literal.items())
            predicted = (1 << (dim_clean-len(ids)-3*gates)) * rho**(4*gates+clean_loss)
            predicted *= sum(n*a**(gates-u)*b**u for u, n in wrong.items())
            assert predicted == literal_mass
            if not raw:
                reference = (1 << (dim_clean-len(ids)-3*gates))*rho**(4*gates)*a**gates
                assert predicted == reference*contract(lift.clauses, sorted(lift.variables), b/a)[0]
            total += 1
    return len(image)*len(representatives), total


def old_energy(clauses, word):
    return sum(not any(word[abs(v)] ^ (v < 0) for v in row) for row in clauses)


def entropy_and_constants():
    rng = Random(134)
    for _ in range(120):
        n = rng.randrange(3, 10)
        clauses = [tuple(rng.choice((-1, 1))*v for v in rng.sample(range(1,n+1), 3))
                   for _ in range(rng.randrange(1, 28))]
        histogram = Counter(old_energy(clauses, dict(enumerate(bits, 1)))
                            for bits in product((0, 1), repeat=n))
        v = min(histogram)
        m = len(clauses)
        assert histogram[v]*(1 << (m-v)) >= (1 << n)
        g = 2*m+sum(lit>0 for row in clauses for lit in row)
        assert g >= 2*m + 3*v and 8*v <= m
        s = 4240*g
        p, bound = row_estimate(m, g, s, v)
        assert p-bound == F(4*g+2*v, s)
        assert bound+(2+F(4, 3*497))*F(m, (1<<18)*s) < F(1, 1<<22)
    assert F(1,497*8480) + F(1,1<<124) + (2+F(4,3*497))*F(1, (1<<18)*8480) < F(1,1<<22)
    assert F(16, 3*22) <= F(1, 4)
    return 120


def input_checks():
    checks = 0
    for yes in (False, True):
        old = old_formula(yes)
        for k in (1, 2):
            lift = RobustMatchingLift(k*old, 13)
            p, bound, recovered, word, width = estimate_numbered(raw_parity_rows(lift))
            rebuilt = RobustMatchingLift(recovered, 13)
            assert all(a == b for a, b in zip(raw_parity_rows(lift), raw_parity_rows(rebuilt), strict=True))
            encoded = rebuilt.encode(word)
            v = old_energy(recovered, word)
            assert v == (0 if yes else 2*k)
            assert excess(lift, encoded) == 2*v
            threshold = F(4*len(lift.gates), 4*len(lift.base)) + F(17*len(recovered), 96*4*len(lift.base))
            assert (p < threshold) == yes
            assert bound < F(1, 1<<22) and width <= 3
            checks += 4*len(lift.base)
    # Native row numbering, proper signed corner reprints and gate recovery in one stream.
    lift = RobustMatchingLift([(-3, -1, -2)], 13)
    expected = recover_source(raw_parity_rows(lift))
    ordinary = tuple(reprinted_clauses(lift))
    assert recover_source(registered_parities(ordinary)) == expected
    physical = 0
    for decorated in (False, True):
        _, _, blocks = print_native(ordinary, decorated)
        output = registered_source_rows(chain.from_iterable(blocks), decorated)
        assert recover_source(registered_parities(output)) == expected
        physical += sum(map(len, blocks))
        del blocks
    return checks, physical


def growing_width_two():
    records = []
    for k in (3, 7):
        positive = [(2*i+1, 2*i+2, 2*((i+1) % k)+1) for i in range(k)]
        for no in (False, True):
            old = ([tuple(s*x for s, x in zip(signs, row))
                    for row in positive for signs in product((-1, 1), repeat=3)]
                   if no else positive)
            lift = RobustMatchingLift(old, 13)
            rows, gates, s = recover_source(raw_parity_rows(lift))
            incidence = Counter(v for scope in {tuple(sorted(map(abs, row))) for row in rows} for v in scope)
            order = sorted(incidence, key=lambda v: (incidence[v], v))
            v, word, width = contract(rows, order)
            assert width == 2 and v == old_energy(rows, word) == (k if no else 0)
            score, radius = row_estimate(len(rows), gates, s, v)
            assert score-radius == F(4*gates+2*v, s) and radius < F(1, 1 << 22)
            records.append((k, no, gates, s))
    return records


if __name__ == "__main__":
    print("Gate-high assignments, local clause tables and logical partitions:", gate_tables(), logical_controls())
    print("True syndrome slices (nonzero clean rows, changed gate truth table):", actual_syndromes())
    print("Direct crossing images, absolute coset partitions:", literal_coset_partitions())
    print("Old optimum multiplicities and universal constants:", entropy_and_constants())
    print("Matched signed row comparisons and numbered microscopic clauses:", input_checks())
    print("Connected width-two controls (size, NO, gates, rows):", growing_width_two())
